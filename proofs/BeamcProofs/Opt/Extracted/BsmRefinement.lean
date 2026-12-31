import BeamcProofs.Opt.Extracted.BsmProduction
import BeamcProofs.Opt.Extracted.BsmFailureUses
import BeamcProofs.Opt.Extracted.BsmSimulation
import BeamcProofs.Opt.Extracted.BsmSoleUse
import BeamcProofs.Opt.Extracted.FactOperands
import BeamcProofs.Opt.FullPassSound.Licm.Budget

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

/-- Strict (`≥ 1` source step on `.next`) variant of `MatchStep`: identical to `MatchStep` on
`.done`, `.blocked`, and `.stuck`, while `.next` explicitly records the first source step
`step source = .next first mid` followed by `Steps step mid rest next`. Used by `WholeFunctionSite`
so every non-`inserted` site automatically yields `≥ 1` source step for `InfiniteTraceRefinesAt`. -/
def StrictMatchStep (step : State World → TracedStep (State World))
    (related : State World → State World → Prop) (source : State World) :
    TracedStep (State World) → Prop
  | .next observed target => ∃ first mid rest next,
      step source = .next first mid ∧ Steps step mid rest next ∧
      eraseInternalEvents (first ++ rest) = eraseInternalEvents observed ∧ related next target
  | .done observed final => MatchStep step related source (.done observed final)
  | .blocked observed target => MatchStep step related source (.blocked observed target)
  | .stuck => True

theorem StrictMatchStep.toMatchStep {step : State World → TracedStep (State World)}
    {related : State World → State World → Prop} {source : State World}
    {tr : TracedStep (State World)}
    (h : StrictMatchStep step related source tr) :
    MatchStep step related source tr := by
  cases tr with
  | next observed target =>
    obtain ⟨first, mid, rest, next, h1, h2, hobs, hrel⟩ := h
    exact ⟨first ++ rest, next, Steps.next h1 h2, hobs, hrel⟩
  | done _ _ => exact h
  | blocked _ _ => exact h
  | stuck => exact h

theorem StrictMatchStep.of_one_step {step : State World → TracedStep (State World)}
    {related : State World → State World → Prop} {source next target : State World}
    {actual observed : Trace}
    (h1 : step source = .next actual next)
    (hobs : eraseInternalEvents actual = eraseInternalEvents observed)
    (hrel : related next target) :
    StrictMatchStep step related source (.next observed target) :=
  ⟨actual, next, [], next, h1, .refl next, by simpa only [List.append_nil] using hobs, hrel⟩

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
  sourceProjection : CoreToFullSsa.program (funIndex := none) sourceCore external = some source
  targetProjection : CoreToFullSsa.program (funIndex := none) targetCore external = some target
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
      rcases hoist_one_ext edit with ⟨_, rfl, _⟩ | ⟨_, _, out, _, _⟩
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


/-! ### Constructive, Substitution- and PC-Relocation-Aware `Site.retained` Discharge -/

/-- Substitution-aware register agreement exempting any `id` satisfying `exempt id`
(in particular `edit.parameter`, fresh target-only values `nm` with `nm.val ≥ before.val_types.val.length`
written by `Site.inserted`, and `edit.result` prior to `edit.index` in the header block).
For every `¬ exempt id`, source and target register reads agree under `table`. -/
def ValuesExcept (table : Slice ssa.ValId) (exempt : ssa.ValId → Prop)
    (beforeEntry afterEntry : List ssa.ValId) (before after : RegFile) : Prop :=
  ∀ id, ¬ exempt id →
    (CoreToFullSsa.operand beforeEntry id).read before =
    (CoreToFullSsa.operand afterEntry (table.val[id.val]?.getD id)).read after

/-- Special case of `ValuesExcept` exempting only the single hoisted header parameter `forb`. -/
abbrev ValuesExceptParam (table : Slice ssa.ValId) (forb : ssa.ValId)
    (beforeEntry afterEntry : List ssa.ValId) (before after : RegFile) : Prop :=
  ValuesExcept table (· = forb) beforeEntry afterEntry before after

/-- A destination value `dst` is preserved by `table` (and cannot alias any other non-exempt `id`
through `table`), as holds for every SSA destination `dst ∉ {edit.result, edit.parameter}`
under `Hoist`'s `m ↦ c` substitution table. -/
def TablePreservesDstExcept (table : Slice ssa.ValId) (exempt : ssa.ValId → Prop)
    (dst : ssa.ValId) : Prop :=
  table.val[dst.val]?.getD dst = dst ∧
  ∀ id, ¬ exempt id → id ≠ dst → table.val[id.val]?.getD id ≠ dst

/-- Special case of `TablePreservesDstExcept` for a single exempted value `forb`. -/
abbrev TablePreservesDst (table : Slice ssa.ValId) (forb dst : ssa.ValId) : Prop :=
  TablePreservesDstExcept table (· = forb) dst

/-- Under a single-alias substitution `m ↦ c` (leaving all `id ≠ m` unchanged), every
destination `dst ∉ {m, c}` satisfies `TablePreservesDstExcept` for ANY `exempt`. -/
theorem tablePreservesDstExcept_of_alias {table : Slice ssa.ValId} {exempt : ssa.ValId → Prop}
    {m c dst : ssa.ValId}
    (hm : table.val[m.val]?.getD m = c)
    (hother : ∀ id, id ≠ m → table.val[id.val]?.getD id = id)
    (hdm : dst ≠ m) (hdc : dst ≠ c) :
    TablePreservesDstExcept table exempt dst := by
  refine ⟨hother dst hdm, fun id _ hid => ?_⟩
  by_cases him : id = m
  · subst him; rw [hm]; exact Ne.symm hdc
  · rw [hother id him]; exact hid

theorem tablePreservesDst_of_alias {table : Slice ssa.ValId} {m c dst : ssa.ValId}
    (hm : table.val[m.val]?.getD m = c)
    (hother : ∀ id, id ≠ m → table.val[id.val]?.getD id = id)
    (hdm : dst ≠ m) (hdc : dst ≠ c) :
    TablePreservesDst table c dst :=
  tablePreservesDstExcept_of_alias hm hother hdm hdc

theorem ValuesExcept.read_replacement {table : Slice ssa.ValId} {exempt : ssa.ValId → Prop}
    {beforeEntry afterEntry : List ssa.ValId} {before after : RegFile}
    (hvals : ValuesExcept table exempt beforeEntry afterEntry before after)
    {id rep : ssa.ValId} (hne : ¬ exempt id) (hrun : opt.ir.r id table = ok rep) :
    (CoreToFullSsa.operand beforeEntry id).read before =
    (CoreToFullSsa.operand afterEntry rep).read after := by
  rw [RewriteSubst.lookup] at hrun
  cases Result.ok_injective hrun
  exact hvals id hne

theorem ValuesExcept.read_operands {table : Slice ssa.ValId} {exempt : ssa.ValId → Prop}
    {beforeIds afterIds : Slice ssa.ValId} {beforeEntry afterEntry : List ssa.ValId}
    {before after : RegFile}
    (hvals : ValuesExcept table exempt beforeEntry afterEntry before after)
    (hnot : ∀ u ∈ beforeIds.val, ¬ exempt u)
    (hrun : opt.ir.r_all beforeIds table = ok afterIds) :
    (beforeIds.val.map (CoreToFullSsa.operand beforeEntry)).mapM (Operand.read before) =
    (afterIds.val.map (CoreToFullSsa.operand afterEntry)).mapM (Operand.read after) := by
  rw [RewriteSubst.operand_rows hrun]
  have aux (ids : List ssa.ValId) (hn : ∀ u ∈ ids, ¬ exempt u) :
      (ids.map (CoreToFullSsa.operand beforeEntry)).mapM (Operand.read before) =
      ((ids.map fun id => table.val[id.val]?.getD id).map (CoreToFullSsa.operand afterEntry)).mapM
        (Operand.read after) := by
    induction ids with
    | nil => rfl
    | cons id rest ih =>
      have hne : ¬ exempt id := hn id (List.mem_cons_self ..)
      have hrest : ∀ u ∈ rest, ¬ exempt u := fun u hm => hn u (List.mem_cons_of_mem _ hm)
      simp only [List.map_cons, List.mapM_cons, hvals id hne, ih hrest]
  exact aux beforeIds.val hnot

theorem ValuesExcept.write {table : Slice ssa.ValId} {exempt : ssa.ValId → Prop} {dst : ssa.ValId}
    {beforeEntry afterEntry : List ssa.ValId} {before after : RegFile}
    (hvals : ValuesExcept table exempt beforeEntry afterEntry before after)
    (hpres : TablePreservesDstExcept table exempt dst) (val : FullVal) :
    ValuesExcept table exempt beforeEntry afterEntry
      (before.write (CoreToFullSsa.slot beforeEntry dst) val)
      (after.write (CoreToFullSsa.slot afterEntry dst) val) := by
  intro id hne
  by_cases hsame : id = dst
  · subst hsame
    simp only [hpres.1, CoreToFullSsa.operand, Operand.read, RegFile.write, ↓reduceIte]
  · have hslotB : CoreToFullSsa.slot beforeEntry id ≠ CoreToFullSsa.slot beforeEntry dst :=
      fun heq => hsame (CoreToFullSsa.slot_injective beforeEntry heq)
    have hslotA : CoreToFullSsa.slot afterEntry (table.val[id.val]?.getD id) ≠
        CoreToFullSsa.slot afterEntry dst :=
      fun heq => hpres.2 id hne hsame (CoreToFullSsa.slot_injective afterEntry heq)
    simpa only [CoreToFullSsa.operand, Operand.read, RegFile.write, hslotB, hslotA,
      hslotB.symm, hslotA.symm, ↓reduceIte] using hvals id hne

/-- Writing a target-only fresh value `nm` (such as `Site.inserted`'s `BsStartMatch` result
with `nm.val ≥ before.val_types.val.length`) preserves `ValuesExcept` whenever no non-exempt
source value maps to `nm` under `table`. -/
theorem ValuesExcept.write_target_exempt {table : Slice ssa.ValId} {exempt : ssa.ValId → Prop}
    {beforeEntry afterEntry : List ssa.ValId} {before after : RegFile}
    (hvals : ValuesExcept table exempt beforeEntry afterEntry before after)
    {nm : ssa.ValId} (hfresh : ∀ id, ¬ exempt id → table.val[id.val]?.getD id ≠ nm)
    (val : FullVal) :
    ValuesExcept table exempt beforeEntry afterEntry
      before (after.write (CoreToFullSsa.slot afterEntry nm) val) := by
  intro id hne
  have hslotA : CoreToFullSsa.slot afterEntry (table.val[id.val]?.getD id) ≠
      CoreToFullSsa.slot afterEntry nm :=
    fun heq => hfresh id hne (CoreToFullSsa.slot_injective afterEntry heq)
  simpa only [CoreToFullSsa.operand, Operand.read, RegFile.write, hslotA, hslotA.symm,
    ↓reduceIte] using hvals id hne

theorem ValuesExcept.foldl_write {table : Slice ssa.ValId} {exempt : ssa.ValId → Prop}
    {beforeEntry afterEntry : List ssa.ValId} {before after : RegFile}
    (hvals : ValuesExcept table exempt beforeEntry afterEntry before after)
    (dsts : List ssa.ValId) (vals : List FullVal)
    (hpres : ∀ d ∈ dsts, TablePreservesDstExcept table exempt d) :
    ValuesExcept table exempt beforeEntry afterEntry
      (((dsts.map (CoreToFullSsa.slot beforeEntry)).zip vals).foldl
        (fun regs (slot, v) => regs.write slot v) before)
      (((dsts.map (CoreToFullSsa.slot afterEntry)).zip vals).foldl
        (fun regs (slot, v) => regs.write slot v) after) := by
  induction dsts generalizing vals before after with
  | nil => exact hvals
  | cons d ds ih =>
    cases vals with
    | nil => exact hvals
    | cons v vs =>
      simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
      exact ih (hvals.write (hpres d (List.mem_cons_self ..)) v) vs
        (fun x hx => hpres x (List.mem_cons_of_mem _ hx))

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

private theorem eraseInternalEvents_charge (runtime : Runtime World) (s : State World) (cost : Nat) :
    eraseInternalEvents (s.charge runtime cost).1 = [] := by
  simp only [State.charge, Spec.charge]
  split <;> rfl

private theorem sameProcess_eq_with_reds {pS pT : Process World} (h : SameProcess pS pT) :
    pS = { pT with reds := pS.reds } := by
  cases pS; cases pT
  simp only [SameProcess, Process.mk.injEq] at h
  obtain ⟨rfl, _, rfl, rfl, rfl⟩ := h
  rfl

private theorem prim_eval_sameProcess (runtime : Runtime World) (caller : Nat)
    {pS pT : Process World} (hproc : SameProcess pS pT) (op : Prim) (args : List FullVal) :
    op.eval runtime caller pS args =
      FullPassSound.Licm.outcomeBudget pS.reds (op.eval runtime caller pT args) := by
  rw [sameProcess_eq_with_reds hproc]
  exact FullPassSound.Licm.primitive_budget runtime caller pT pS.reds op args

private theorem jump_step_eq (runtime : Runtime World) (s : State World) (tgt : Nat) :
    ∃ tr, jump runtime s tgt = .next tr (startFailureState runtime s tgt) ∧
      eraseInternalEvents tr = [] := by
  unfold jump startFailureState
  by_cases hback : tgt ≤ s.frame.point.pc
  · simp only [hback, ↓reduceIte]
    refine ⟨(s.charge runtime 1).1, rfl, ?_⟩
    simp only [State.charge, Spec.charge]
    split <;> rfl
  · simp only [hback, ↓reduceIte]
    exact ⟨[], rfl, rfl⟩

/-- For any retained `SsaInstr` `ins` whose `opt.ir.instr_uses` omits `forb` and whose
substituted image `ins'` (`opt.ir.instr_subst_uses ins table = ok ins'`) both project to
`FullSsa.PrimBlock`s (`pbS` in `before`, `pbT` in `after`), `ValuesExceptParam` guarantees:
1. `pbS.args.mapM (Operand.read rS) = pbT.args.mapM (Operand.read rT)` (handling both `m ↦ c`
   substituted operands and untouched operands);
2. `pbS.replacements` and `pbT.replacements` write the exact same SSA destination list `dsts`
   under `beforeEntry` and `afterEntry`. -/
theorem prim_subst_operands_and_dsts {before after : ssa.SsaFunction}
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {linkBefore linkAfter : CoreToFullSsa.Link}
    {table : Slice ssa.ValId} {exempt : ssa.ValId → Prop}
    {ins ins' : ssa.SsaInstr} {us : Specret.Values} {pbS pbT : PrimBlock}
    {rS rT : RegFile}
    (huses : opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us)
    (hnot : ∀ u ∈ us.val, ¬ exempt u)
    (hsubst : opt.ir.instr_subst_uses ins table = ok ins')
    (hvt : ∀ (v : ssa.ValId) ty, before.val_types.val[v.val]? = some ty → after.val_types.val[v.val]? = some ty)
    (hlit : ∀ id, linkAfter.literal id = linkBefore.literal id)
    (hprojS : CoreToFullSsa.instr before baseBefore beforeEntry ins linkBefore = some (.prim pbS))
    (hprojT : CoreToFullSsa.instr after baseAfter afterEntry ins' linkAfter = some (.prim pbT))
    (hvals : ValuesExcept table exempt beforeEntry afterEntry rS rT) :
    pbS.args.mapM (Operand.read rS) = pbT.args.mapM (Operand.read rT) ∧
    ∃ dsts : List ssa.ValId,
      pbS.replacements = dsts.map (CoreToFullSsa.slot beforeEntry) ∧
      pbT.replacements = dsts.map (CoreToFullSsa.slot afterEntry) := by
  have push1 : ∀ {x : ssa.ValId} {v : Specret.Values},
      alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) x = ok v → (∀ u ∈ v.val, ¬ exempt u) → ¬ exempt x := by
    intro x v hp hnc
    have hv := BeamcProofs.Ssa.push_ok _ _ _ hp
    exact hnc x (by rw [hv]; simp)
  have push2 : ∀ {x y : ssa.ValId} {v1 v2 : Specret.Values},
      alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) x = ok v1 →
      alloc.vec.Vec.push v1 y = ok v2 → (∀ u ∈ v2.val, ¬ exempt u) → ¬ exempt x ∧ ¬ exempt y := by
    intro x y v1 v2 hp1 hp2 hnc
    have hv1 := BeamcProofs.Ssa.push_ok _ _ _ hp1
    have hv2 := BeamcProofs.Ssa.push_ok _ _ _ hp2
    exact ⟨hnc x (by rw [hv2, hv1]; simp), hnc y (by rw [hv2, hv1]; simp)⟩
  cases ins with
  | ConstSmall dst n =>
    cases Result.ok_injective hsubst
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    obtain ⟨vS, hvS, hprojS⟩ := option_bind_some_of hprojS
    obtain ⟨vT, hvT, hprojT⟩ := option_bind_some_of hprojT
    have hvS' :
        (match before.val_types.val[dst.val]? with
          | some .Term => some (FullVal.int n.val)
          | some .I64 => some (FullVal.i64 (Int64.ofInt n.val))
          | some .Bool => if n.val = 0 then some (FullVal.bool false) else if n.val = 1 then some (FullVal.bool true) else none
          | _ => none) = some vS := hvS
    have hvT' :
        (match after.val_types.val[dst.val]? with
          | some .Term => some (FullVal.int n.val)
          | some .I64 => some (FullVal.i64 (Int64.ofInt n.val))
          | some .Bool => if n.val = 0 then some (FullVal.bool false) else if n.val = 1 then some (FullVal.bool true) else none
          | _ => none) = some vT := hvT
    cases hty : before.val_types.val[dst.val]? with
    | none => simp [hty] at hvS'
    | some ty =>
      have htyA := hvt dst ty hty
      rw [hty] at hvS'; rw [htyA] at hvT'
      have hveq : vS = vT := Option.some.inj (hvS'.symm.trans hvT')
      subst hveq
      cases Block.prim.inj (Option.some.inj hprojS)
      cases Block.prim.inj (Option.some.inj hprojT)
      exact ⟨rfl, [dst], rfl, rfl⟩
  | ConstAtom dst atom =>
    cases Result.ok_injective hsubst
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    cases Block.prim.inj (Option.some.inj hprojS)
    cases Block.prim.inj (Option.some.inj hprojT)
    exact ⟨rfl, [dst], rfl, rfl⟩
  | ConstNil dst =>
    cases Result.ok_injective hsubst
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    cases Block.prim.inj (Option.some.inj hprojS)
    cases Block.prim.inj (Option.some.inj hprojT)
    exact ⟨rfl, [dst], rfl, rfl⟩
  | ConstLiteral dst id =>
    cases Result.ok_injective hsubst
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    obtain ⟨vtS, hvtS, hprojS⟩ := option_bind_some_of hprojS
    cases vtS <;> try cases hprojS
    obtain ⟨vS, hvS, hprojS⟩ := option_bind_some_of hprojS
    obtain ⟨vtT, _, hprojT⟩ := option_bind_some_of hprojT
    cases vtT <;> try cases hprojT
    obtain ⟨vT, hvT, hprojT⟩ := option_bind_some_of hprojT
    have hveq : vS = vT := Option.some.inj (hvS.symm.trans ((hlit id.val).symm.trans hvT))
    subst hveq
    cases Block.prim.inj (Option.some.inj hprojS)
    cases Block.prim.inj (Option.some.inj hprojT)
    exact ⟨rfl, [dst], rfl, rfl⟩
  | ConstFloatBits dst bits =>
    cases Result.ok_injective hsubst
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    have hS :
        (match before.val_types.val[dst.val]? with
          | some .Term => some (Block.prim ⟨.move, [.constant (.floatBits (UInt64.ofNat bits.val))], [CoreToFullSsa.slot beforeEntry dst], none⟩)
          | some .F64 => some (Block.prim ⟨.move, [.constant (.f64 (UInt64.ofNat bits.val))], [CoreToFullSsa.slot beforeEntry dst], none⟩)
          | _ => none) = some (.prim pbS) := hprojS
    have hT :
        (match after.val_types.val[dst.val]? with
          | some .Term => some (Block.prim ⟨.move, [.constant (.floatBits (UInt64.ofNat bits.val))], [CoreToFullSsa.slot afterEntry dst], none⟩)
          | some .F64 => some (Block.prim ⟨.move, [.constant (.f64 (UInt64.ofNat bits.val))], [CoreToFullSsa.slot afterEntry dst], none⟩)
          | _ => none) = some (.prim pbT) := hprojT
    cases hty : before.val_types.val[dst.val]? with
    | none => simp [hty] at hS
    | some ty =>
      have htyA := hvt dst ty hty
      cases ty <;> simp [hty, htyA] at hS hT
      · cases hS; cases hT; exact ⟨rfl, [dst], rfl, rfl⟩
      · cases hS; cases hT; exact ⟨rfl, [dst], rfl, rfl⟩
  | BoxI64 dst src =>
    have hne := push1 huses hnot
    obtain ⟨src1, hsrc1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
    cases Result.ok_injective hsubst
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    cases Block.prim.inj (Option.some.inj hprojS)
    cases Block.prim.inj (Option.some.inj hprojT)
    refine ⟨?_, [dst], rfl, rfl⟩
    simp only [List.mapM_cons, List.mapM_nil, hvals.read_replacement hne hsrc1]
  | UnboxI64 dst src fail =>
    have hne := push1 huses hnot
    obtain ⟨src1, hsrc1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
    cases Result.ok_injective hsubst
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    obtain ⟨_, _, hprojS⟩ := option_bind_some_of hprojS
    obtain ⟨_, _, hprojT⟩ := option_bind_some_of hprojT
    cases Block.prim.inj (Option.some.inj hprojS)
    cases Block.prim.inj (Option.some.inj hprojT)
    refine ⟨?_, [dst], rfl, rfl⟩
    simp only [List.mapM_cons, List.mapM_nil, hvals.read_replacement hne hsrc1]
  | Add dst lhs rhs fail | Sub dst lhs rhs fail | Mul dst lhs rhs fail =>
    obtain ⟨v1, hp1, hp2⟩ := (bind_eq_ok _ _ _).mp huses
    obtain ⟨hl, hr⟩ := push2 hp1 hp2 hnot
    obtain ⟨lhs1, hlhs1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
    obtain ⟨rhs1, hrhs1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
    cases Result.ok_injective hsubst
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    obtain ⟨_, _, hprojS⟩ := option_bind_some_of hprojS
    obtain ⟨_, _, hprojT⟩ := option_bind_some_of hprojT
    cases Block.prim.inj (Option.some.inj hprojS)
    cases Block.prim.inj (Option.some.inj hprojT)
    refine ⟨?_, [dst], rfl, rfl⟩
    simp only [List.mapM_cons, List.mapM_nil,
      hvals.read_replacement hl hlhs1, hvals.read_replacement hr hrhs1]
  | IntDiv dst lhs rhs fail =>
    obtain ⟨v1, hp1, hp2⟩ := (bind_eq_ok _ _ _).mp huses
    obtain ⟨hl, hr⟩ := push2 hp1 hp2 hnot
    obtain ⟨lhs1, hlhs1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
    obtain ⟨rhs1, hrhs1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
    cases Result.ok_injective hsubst
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    have hdivS :
        (do
          let raw ← match before.val_types.val[dst.val]?, before.val_types.val[lhs.val]?, before.val_types.val[rhs.val]? with
            | some .Term, some .Term, some .Term => some false
            | some .I64, some .I64, some .I64 => some true
            | _, _, _ => none
          let exit ← (do
            let b ← before.blocks.val[fail.val]?
            if b.params.val.isEmpty then some (some (CoreToFullSsa.blockPc before baseBefore fail.val)) else none)
          let prim := if false then Prim.intRem raw else Prim.intDiv raw
          return Block.prim ⟨prim, [CoreToFullSsa.operand beforeEntry lhs, CoreToFullSsa.operand beforeEntry rhs],
            [CoreToFullSsa.slot beforeEntry dst], exit⟩) = some (.prim pbS) := hprojS
    have hdivT :
        (do
          let raw ← match after.val_types.val[dst.val]?, after.val_types.val[lhs1.val]?, after.val_types.val[rhs1.val]? with
            | some .Term, some .Term, some .Term => some false
            | some .I64, some .I64, some .I64 => some true
            | _, _, _ => none
          let exit ← (do
            let b ← after.blocks.val[fail.val]?
            if b.params.val.isEmpty then some (some (CoreToFullSsa.blockPc after baseAfter fail.val)) else none)
          let prim := if false then Prim.intRem raw else Prim.intDiv raw
          return Block.prim ⟨prim, [CoreToFullSsa.operand afterEntry lhs1, CoreToFullSsa.operand afterEntry rhs1],
            [CoreToFullSsa.slot afterEntry dst], exit⟩) = some (.prim pbT) := hprojT
    simp only [Option.bind_eq_bind, pure] at hdivS hdivT
    have hS : pbS.args = [CoreToFullSsa.operand beforeEntry lhs, CoreToFullSsa.operand beforeEntry rhs] ∧
        pbS.replacements = [CoreToFullSsa.slot beforeEntry dst] := by
      split at hdivS
      · simp only [Option.bind_some] at hdivS
        obtain ⟨_, _, hEq⟩ := option_bind_some_of hdivS
        cases Block.prim.inj (Option.some.inj hEq); exact ⟨rfl, rfl⟩
      · simp only [Option.bind_some] at hdivS
        obtain ⟨_, _, hEq⟩ := option_bind_some_of hdivS
        cases Block.prim.inj (Option.some.inj hEq); exact ⟨rfl, rfl⟩
      · simp only [Option.bind_none] at hdivS; cases hdivS
    have hT : pbT.args = [CoreToFullSsa.operand afterEntry lhs1, CoreToFullSsa.operand afterEntry rhs1] ∧
        pbT.replacements = [CoreToFullSsa.slot afterEntry dst] := by
      split at hdivT
      · simp only [Option.bind_some] at hdivT
        obtain ⟨_, _, hEq⟩ := option_bind_some_of hdivT
        cases Block.prim.inj (Option.some.inj hEq); exact ⟨rfl, rfl⟩
      · simp only [Option.bind_some] at hdivT
        obtain ⟨_, _, hEq⟩ := option_bind_some_of hdivT
        cases Block.prim.inj (Option.some.inj hEq); exact ⟨rfl, rfl⟩
      · simp only [Option.bind_none] at hdivT; cases hdivT
    rw [hS.1, hT.1, hS.2, hT.2]
    refine ⟨?_, [dst], rfl, rfl⟩
    simp only [List.mapM_cons, List.mapM_nil,
      hvals.read_replacement hl hlhs1, hvals.read_replacement hr hrhs1]
  | IntRem dst lhs rhs fail =>
    obtain ⟨v1, hp1, hp2⟩ := (bind_eq_ok _ _ _).mp huses
    obtain ⟨hl, hr⟩ := push2 hp1 hp2 hnot
    obtain ⟨lhs1, hlhs1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
    obtain ⟨rhs1, hrhs1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
    cases Result.ok_injective hsubst
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    have hdivS :
        (do
          let raw ← match before.val_types.val[dst.val]?, before.val_types.val[lhs.val]?, before.val_types.val[rhs.val]? with
            | some .Term, some .Term, some .Term => some false
            | some .I64, some .I64, some .I64 => some true
            | _, _, _ => none
          let exit ← (do
            let b ← before.blocks.val[fail.val]?
            if b.params.val.isEmpty then some (some (CoreToFullSsa.blockPc before baseBefore fail.val)) else none)
          let prim := if true then Prim.intRem raw else Prim.intDiv raw
          return Block.prim ⟨prim, [CoreToFullSsa.operand beforeEntry lhs, CoreToFullSsa.operand beforeEntry rhs],
            [CoreToFullSsa.slot beforeEntry dst], exit⟩) = some (.prim pbS) := hprojS
    have hdivT :
        (do
          let raw ← match after.val_types.val[dst.val]?, after.val_types.val[lhs1.val]?, after.val_types.val[rhs1.val]? with
            | some .Term, some .Term, some .Term => some false
            | some .I64, some .I64, some .I64 => some true
            | _, _, _ => none
          let exit ← (do
            let b ← after.blocks.val[fail.val]?
            if b.params.val.isEmpty then some (some (CoreToFullSsa.blockPc after baseAfter fail.val)) else none)
          let prim := if true then Prim.intRem raw else Prim.intDiv raw
          return Block.prim ⟨prim, [CoreToFullSsa.operand afterEntry lhs1, CoreToFullSsa.operand afterEntry rhs1],
            [CoreToFullSsa.slot afterEntry dst], exit⟩) = some (.prim pbT) := hprojT
    simp only [Option.bind_eq_bind, pure] at hdivS hdivT
    have hS : pbS.args = [CoreToFullSsa.operand beforeEntry lhs, CoreToFullSsa.operand beforeEntry rhs] ∧
        pbS.replacements = [CoreToFullSsa.slot beforeEntry dst] := by
      split at hdivS
      · simp only [Option.bind_some] at hdivS
        obtain ⟨_, _, hEq⟩ := option_bind_some_of hdivS
        cases Block.prim.inj (Option.some.inj hEq); exact ⟨rfl, rfl⟩
      · simp only [Option.bind_some] at hdivS
        obtain ⟨_, _, hEq⟩ := option_bind_some_of hdivS
        cases Block.prim.inj (Option.some.inj hEq); exact ⟨rfl, rfl⟩
      · simp only [Option.bind_none] at hdivS; cases hdivS
    have hT : pbT.args = [CoreToFullSsa.operand afterEntry lhs1, CoreToFullSsa.operand afterEntry rhs1] ∧
        pbT.replacements = [CoreToFullSsa.slot afterEntry dst] := by
      split at hdivT
      · simp only [Option.bind_some] at hdivT
        obtain ⟨_, _, hEq⟩ := option_bind_some_of hdivT
        cases Block.prim.inj (Option.some.inj hEq); exact ⟨rfl, rfl⟩
      · simp only [Option.bind_some] at hdivT
        obtain ⟨_, _, hEq⟩ := option_bind_some_of hdivT
        cases Block.prim.inj (Option.some.inj hEq); exact ⟨rfl, rfl⟩
      · simp only [Option.bind_none] at hdivT; cases hdivT
    rw [hS.1, hT.1, hS.2, hT.2]
    refine ⟨?_, [dst], rfl, rfl⟩
    simp only [List.mapM_cons, List.mapM_nil,
      hvals.read_replacement hl hlhs1, hvals.read_replacement hr hrhs1]
  | CmpEq dst lhs rhs | CmpLt dst lhs rhs =>
    obtain ⟨v1, hp1, hp2⟩ := (bind_eq_ok _ _ _).mp huses
    obtain ⟨hl, hr⟩ := push2 hp1 hp2 hnot
    obtain ⟨lhs1, hlhs1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
    obtain ⟨rhs1, hrhs1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
    cases Result.ok_injective hsubst
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    split at hprojS <;> try cases hprojS
    split at hprojT <;> try cases hprojT
    obtain ⟨_, _, hEqS⟩ := option_map_some_of hprojS
    obtain ⟨_, _, hEqT⟩ := option_map_some_of hprojT
    cases Block.prim.inj hEqS; cases Block.prim.inj hEqT
    refine ⟨?_, [dst], rfl, rfl⟩
    simp only [List.mapM_cons, List.mapM_nil,
      hvals.read_replacement hl hlhs1, hvals.read_replacement hr hrhs1]
  | Prim dsts op args fail =>
    have happ := FactOperands.append_uses huses
    rw [vec_new_val_nil, List.nil_append, BeamcProofs.Ssa.deref_val] at happ
    rw [happ] at hnot
    simp only [opt.ir.instr_subst_uses, alloc.vec.Vec.deref_mut, lift, bind_ok] at hsubst
    obtain ⟨s1, hs1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
    cases Result.ok_injective hsubst
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    split at hprojS
    · cases hdv : dsts.val <;> rw [hdv] at hprojS
      · cases hprojS
      · rename_i d ds; cases ds <;> cases hprojS
    · split at hprojT
      · cases hdv : dsts.val <;> rw [hdv] at hprojT
        · cases hprojT
        · rename_i d ds; cases ds <;> cases hprojT
      · obtain ⟨_, _, hprojS⟩ := option_bind_some_of hprojS
        obtain ⟨_, _, hprojS⟩ := option_bind_some_of hprojS
        obtain ⟨_, _, hprojT⟩ := option_bind_some_of hprojT
        obtain ⟨_, _, hprojT⟩ := option_bind_some_of hprojT
        cases Block.prim.inj (Option.some.inj hprojS)
        cases Block.prim.inj (Option.some.inj hprojT)
        exact ⟨hvals.read_operands hnot hs1, dsts.val, rfl, rfl⟩
  | MakeFun dst id free =>
    have happ := FactOperands.append_uses huses
    rw [vec_new_val_nil, List.nil_append, BeamcProofs.Ssa.deref_val] at happ
    rw [happ] at hnot
    simp only [opt.ir.instr_subst_uses, alloc.vec.Vec.deref_mut, lift, bind_ok] at hsubst
    obtain ⟨s1, hs1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
    cases Result.ok_injective hsubst
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    obtain ⟨⟨calS, _⟩, _, hprojS⟩ := option_bind_some_of hprojS
    obtain ⟨fnS, _, hprojS⟩ := option_bind_some_of hprojS
    by_cases hlenS : fnS.signature.captures = free.val.length
    · simp only [hlenS, ↓reduceIte] at hprojS
      obtain ⟨⟨calT, _⟩, _, hprojT⟩ := option_bind_some_of hprojT
      obtain ⟨fnT, _, hprojT⟩ := option_bind_some_of hprojT
      by_cases hlenT : fnT.signature.captures = (({ slice := s1 } : alloc.vec.Vec ssa.ValId).val).length
      · simp only [hlenT, ↓reduceIte] at hprojT
        cases Block.prim.inj (Option.some.inj hprojS)
        cases Block.prim.inj (Option.some.inj hprojT)
        exact ⟨hvals.read_operands hnot hs1, [dst], rfl, rfl⟩
      · simp [hlenT] at hprojT
    · simp [hlenS] at hprojS
  | MakeTuple dst args _ =>
    have happ := FactOperands.append_uses huses
    rw [vec_new_val_nil, List.nil_append, BeamcProofs.Ssa.deref_val] at happ
    rw [happ] at hnot
    simp only [opt.ir.instr_subst_uses, alloc.vec.Vec.deref_mut, lift, bind_ok] at hsubst
    obtain ⟨s1, hs1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
    cases Result.ok_injective hsubst
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    cases Block.prim.inj (Option.some.inj hprojS)
    cases Block.prim.inj (Option.some.inj hprojT)
    exact ⟨hvals.read_operands hnot hs1, [dst], rfl, rfl⟩
  | TupleGet dst src _ | ConsHead dst src | ConsTail dst src =>
    have hne := push1 huses hnot
    obtain ⟨src1, hsrc1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
    cases Result.ok_injective hsubst
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    cases Block.prim.inj (Option.some.inj hprojS)
    cases Block.prim.inj (Option.some.inj hprojT)
    refine ⟨?_, [dst], rfl, rfl⟩
    simp only [List.mapM_cons, List.mapM_nil, hvals.read_replacement hne hsrc1]
  | Send dst pid msg _ =>
    obtain ⟨v1, hp1, hp2⟩ := (bind_eq_ok _ _ _).mp huses
    obtain ⟨hp, hm⟩ := push2 hp1 hp2 hnot
    obtain ⟨pid1, hpid1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
    obtain ⟨msg1, hmsg1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
    cases Result.ok_injective hsubst
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    cases Block.prim.inj (Option.some.inj hprojS)
    cases Block.prim.inj (Option.some.inj hprojT)
    refine ⟨?_, [dst], rfl, rfl⟩
    simp only [List.mapM_cons, List.mapM_nil,
      hvals.read_replacement hp hpid1, hvals.read_replacement hm hmsg1]
  | RecvRemove =>
    cases Result.ok_injective hsubst
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    cases Block.prim.inj (Option.some.inj hprojS)
    cases Block.prim.inj (Option.some.inj hprojT)
    exact ⟨rfl, [], rfl, rfl⟩
  | HeapCheck _ =>
    cases Result.ok_injective hsubst
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    cases Block.prim.inj (Option.some.inj hprojS)
    cases Block.prim.inj (Option.some.inj hprojT)
    exact ⟨rfl, [], rfl, rfl⟩
  | Line _ =>
    cases Result.ok_injective hsubst
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    cases Block.prim.inj (Option.some.inj hprojS)
    cases Block.prim.inj (Option.some.inj hprojT)
    exact ⟨rfl, [], rfl, rfl⟩
  | CallDirect _ _ _ fail =>
    cases fail with
    | some _ => simp [CoreToFullSsa.instr] at hprojS
    | none =>
      simp only [CoreToFullSsa.instr] at hprojS
      obtain ⟨_, _, hEq⟩ := option_map_some_of hprojS
      cases hEq
  | CallBif _ _ _ _ fail | CallApply _ _ _ _ fail | CallFun _ _ _ fail =>
    cases fail <;> simp [CoreToFullSsa.instr] at hprojS
  | RedsCheck _ | MakeCons _ _ _ | RecvPeek _ _ | RecvWait _ _ =>
    simp [CoreToFullSsa.instr] at hprojS

/-- **Constructive `Site.retained` discharge for retained primitive instructions** under real
`apply_subst` (`m ↦ c`) and independent relocated PCs (`s.frame.point` vs `t.frame.point`):
- `SoleUseAtStart` proves no operand of `ins` is `edit.parameter`;
- `ValuesExceptParam` (which enforces `s.regs[m] = t.regs[c]` and agreement on all other SSA
  values) guarantees `pbS.args` and the substituted `pbT.args` read identical `FullVal`s;
- `TablePreservesDst` preserves `ValuesExceptParam` across the resulting `bindResults` writes;
- `charge_events` discharges backward-edge reduction-charge silence on fail-block jumps even
  when PC relocation flips jump direction. -/
theorem Site.retained_of_soleUse_prim {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    {related : State World → State World → Prop} {s t : State World}
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {linkBefore linkAfter : CoreToFullSsa.Link}
    {b k : Nat} {blk : ssa.SsaBlock} {ins ins' : ssa.SsaInstr} {us : Specret.Values}
    {pbS pbT : PrimBlock} {exempt : ssa.ValId → Prop}
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (hblk : before.blocks.val[b]? = some blk)
    (hins : blk.instrs.val[k]? = some ins)
    (hne : ¬ (b = h.val ∧ k = edit.index.val))
    (huses : opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us)
    (hsubst : opt.ir.instr_subst_uses ins edit.rest = ok ins')
    (hvt : ∀ (v : ssa.ValId) ty, before.val_types.val[v.val]? = some ty → after.val_types.val[v.val]? = some ty)
    (hlit : ∀ id, linkAfter.literal id = linkBefore.literal id)
    (hprojS : CoreToFullSsa.instr before baseBefore beforeEntry ins linkBefore = some (.prim pbS))
    (hprojT : CoreToFullSsa.instr after baseAfter afterEntry ins' linkAfter = some (.prim pbT))
    (hsrcCode : CoreToFullSsa.codeAt source s = some (.prim pbS))
    (htgtCode : CoreToFullSsa.codeAt target t = some (.prim pbT))
    (hop : pbS.op = pbT.op)
    (hproc : SameProcess s.process t.process)
    (hmod : s.currentModule = t.currentModule)
    (hvals : ValuesExcept edit.rest exempt beforeEntry afterEntry s.frame.regs t.frame.regs)
    (hexempt : ∀ u ∈ us.val, u ≠ edit.parameter → ¬ exempt u)
    (hdsts : ∀ (dsts : List ssa.ValId), pbS.replacements = dsts.map (CoreToFullSsa.slot beforeEntry) →
      pbT.replacements = dsts.map (CoreToFullSsa.slot afterEntry) →
      ∀ d ∈ dsts, TablePreservesDstExcept edit.rest exempt d)
    (hnextRel : ∀ procS procT rS rT,
      SameProcess procS procT →
      ValuesExcept edit.rest exempt beforeEntry afterEntry rS rT →
      related ({ s with process := procS }.advance.withRegs rS)
        ({ t with process := procT }.advance.withRegs rT))
    (hfailRel : ∀ exc procS procT tr,
      SameProcess procS procT →
      match pbS.failBlock, pbT.failBlock with
      | some pS, some pT =>
        related (startFailureState runtime { s with process := procS } pS)
          (startFailureState runtime { t with process := procT } pT)
      | none, none =>
        step runtime source s = (({ s with process := procS } : State World).raise exc).prepend tr →
        StrictMatchStep (step runtime source) related s
          ((({ t with process := procT } : State World).raise exc).prepend tr)
      | _, _ => False) :
    StrictMatchStep (step runtime source) related s (step runtime target t) := by
  have hnotMem : edit.parameter ∉ us.val := (hsole b blk hblk).2 k ins hins hne us huses
  have hnotEx : ∀ u ∈ us.val, ¬ exempt u := fun u hu => hexempt u hu (fun heq => hnotMem (heq ▸ hu))
  obtain ⟨hargs, dsts, hrepS, hrepT⟩ :=
    prim_subst_operands_and_dsts huses hnotEx hsubst hvt hlit hprojS hprojT hvals
  have hpres := hdsts dsts hrepS hrepT
  have hsrc : step runtime source s = execPrim runtime s pbS := by
    change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some x => exec runtime source s x) = _
    rw [hsrcCode]; rfl
  have htgt : step runtime target t = execPrim runtime t pbT := by
    change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some x => exec runtime target t x) = _
    rw [htgtCode]; rfl
  rw [htgt]
  unfold execPrim
  cases hreadT : pbT.args.mapM (Operand.read t.frame.regs) with
  | none => trivial
  | some args =>
    dsimp only
    have hreadS : pbS.args.mapM (Operand.read s.frame.regs) = some args := hargs.trans hreadT
    have hevalRel := prim_eval_sameProcess runtime t.currentModule hproc pbT.op args
    cases heval : pbT.op.eval runtime t.currentModule t.process args with
    | malformed => trivial
    | values defs procT tr =>
      rw [heval] at hevalRel
      dsimp only [FullPassSound.Licm.outcomeBudget] at hevalRel
      have hprocSame : SameProcess { procT with reds := s.process.reds } procT := rfl
      dsimp only [bindResults]
      by_cases hlen : pbT.replacements.length = defs.length
      · have hlenS : pbS.replacements.length = defs.length := by
          rw [hrepS, List.length_map]; rw [hrepT, List.length_map] at hlen; exact hlen
        simp only [hlen, ↓reduceIte]
        have hstepS : step runtime source s =
            .next tr ({ s with process := { procT with reds := s.process.reds } }.advance.withRegs
              ((pbS.replacements.zip defs).foldl (fun v (slot, x) => v.write slot x) s.frame.regs)) := by
          rw [hsrc]
          simp only [execPrim, hreadS, hop, hmod, hevalRel, bindResults, hlenS, ↓reduceIte]
        refine StrictMatchStep.of_one_step hstepS (by simp) ?_
        rw [hrepS, hrepT]
        exact hnextRel _ _ _ _ hprocSame (hvals.foldl_write dsts defs hpres)
      · simp only [hlen, ↓reduceIte]; trivial
    | failed exc procT tr =>
      rw [heval] at hevalRel
      dsimp only [FullPassSound.Licm.outcomeBudget] at hevalRel
      have hprocSame : SameProcess { procT with reds := s.process.reds } procT := rfl
      dsimp only
      have hfail := hfailRel exc { procT with reds := s.process.reds } procT tr hprocSame
      cases hfbS : pbS.failBlock <;> cases hfbT : pbT.failBlock <;>
        rw [hfbS, hfbT] at hfail
      · exact hfail (by rw [hsrc]; simp only [execPrim, hreadS, hop, hmod, hevalRel, hfbS])
      · exact False.elim hfail
      · exact False.elim hfail
      · rename_i pS pT
        obtain ⟨trS, hjS, hevS⟩ := jump_step_eq runtime { s with process := { procT with reds := s.process.reds } } pS
        obtain ⟨trT, hjT, hevT⟩ := jump_step_eq runtime { t with process := procT } pT
        have hstepS : step runtime source s =
            .next (tr ++ trS) (startFailureState runtime { s with process := { procT with reds := s.process.reds } } pS) := by
          rw [hsrc]
          simp only [execPrim, hreadS, hop, hmod, hevalRel, hfbS, hjS, TracedStep.prepend]
        simp only [hjT, TracedStep.prepend]
        exact StrictMatchStep.of_one_step hstepS
          (by simp only [eraseInternalEvents_append, hevS, hevT]) hfail

/-- **Constructive `Site.retained` discharge for `Jump` terminators** under real
`apply_subst` (`m ↦ c`) and independent relocated PCs: `SoleUseAtStart` guarantees `args`
does not read `edit.parameter`, so `ValuesExceptParam` proves the source and substituted
target edge arguments evaluate to the exact same `FullVal` list. -/
theorem Site.retained_of_soleUse_jump {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    {related : State World → State World → Prop} {s t : State World}
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {localBefore localAfter : ssa.FuncId → Option Nat}
    {linkBefore linkAfter : CoreToFullSsa.Link}
    {b : Nat} {blk : ssa.SsaBlock} {dst : ssa.BlockId} {args : Specret.Values}
    {tm' : ssa.SsaTerm} {us : Specret.Values} {ftS ftT : Term}
    {dstBlkS dstBlkT : ssa.SsaBlock} {exempt : ssa.ValId → Prop}
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (hblk : before.blocks.val[b]? = some blk)
    (hterm : blk.term = .Jump dst args)
    (huses : opt.ir.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok us)
    (hsubst : opt.ir.term_subst_uses blk.term edit.rest = ok tm')
    (hprojS : CoreToFullSsa.term before baseBefore beforeEntry localBefore blk.term linkBefore = some ftS)
    (hprojT : CoreToFullSsa.term after baseAfter afterEntry localAfter tm' linkAfter = some ftT)
    (hsrcCode : CoreToFullSsa.codeAt source s = some (.control ftS))
    (htgtCode : CoreToFullSsa.codeAt target t = some (.control ftT))
    (hdstS : before.blocks.val[dst.val]? = some dstBlkS)
    (hdstT : after.blocks.val[dst.val]? = some dstBlkT)
    (hparams : dstBlkT.params = dstBlkS.params)
    (hvals : ValuesExcept edit.rest exempt beforeEntry afterEntry s.frame.regs t.frame.regs)
    (hexempt : ∀ u ∈ us.val, u ≠ edit.parameter → ¬ exempt u)
    (hjumpRel : ∀ vals : List FullVal,
      vals.length = dstBlkS.params.val.length →
      (args.val.map (CoreToFullSsa.operand beforeEntry)).mapM (Operand.read s.frame.regs) = some vals →
      related
        (startFailureState runtime
          (s.withRegs (((dstBlkS.params.val.map (CoreToFullSsa.slot beforeEntry)).zip vals).foldl
            (fun regs (slot, v) => regs.write slot v) s.frame.regs))
          (CoreToFullSsa.blockPc before baseBefore dst.val))
        (startFailureState runtime
          (t.withRegs (((dstBlkS.params.val.map (CoreToFullSsa.slot afterEntry)).zip vals).foldl
            (fun regs (slot, v) => regs.write slot v) t.frame.regs))
          (CoreToFullSsa.blockPc after baseAfter dst.val))) :
    StrictMatchStep (step runtime source) related s (step runtime target t) := by
  have hnotMem : edit.parameter ∉ us.val := (hsole b blk hblk).1 us huses
  have hnotEx : ∀ u ∈ us.val, ¬ exempt u := fun u hu => hexempt u hu (fun heq => hnotMem (heq ▸ hu))
  rw [hterm] at huses hsubst hprojS
  have happ := FactOperands.append_uses huses
  rw [vec_new_val_nil, List.nil_append, BeamcProofs.Ssa.deref_val] at happ
  rw [happ] at hnotEx
  simp only [opt.ir.term_subst_uses, alloc.vec.Vec.deref_mut, lift, bind_ok] at hsubst
  obtain ⟨s1, hs1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
  cases Result.ok_injective hsubst
  have hargsEq := hvals.read_operands hnotEx hs1
  simp only [CoreToFullSsa.term, CoreToFullSsa.edge, hdstS, hdstT] at hprojS hprojT
  have hlenEq : s1.val.length = args.val.length := by
    rw [RewriteSubst.operand_rows hs1, List.length_map]; rfl
  have hlenEqV : (({ slice := s1 } : alloc.vec.Vec ssa.ValId).val).length = args.val.length := hlenEq
  by_cases hlen : dstBlkS.params.val.length = args.val.length
  · have hlenT : dstBlkS.params.val.length = s1.val.length := hlen.trans hlenEq.symm
    simp [hlen, hlenEqV, hparams] at hprojS hprojT
    subst ftS; subst ftT
    have hsrc : step runtime source s = execTerm runtime source s
        (.condBr (.constant (.bool true))
          ⟨CoreToFullSsa.blockPc before baseBefore dst.val,
            (dstBlkS.params.val.zip args.val).map (fun (d, a) => (CoreToFullSsa.slot beforeEntry d, CoreToFullSsa.operand beforeEntry a))⟩
          ⟨CoreToFullSsa.blockPc before baseBefore dst.val,
            (dstBlkS.params.val.zip args.val).map (fun (d, a) => (CoreToFullSsa.slot beforeEntry d, CoreToFullSsa.operand beforeEntry a))⟩) := by
      change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some x => exec runtime source s x) = _
      rw [hsrcCode]; rfl
    have htgt : step runtime target t = execTerm runtime target t
        (.condBr (.constant (.bool true))
          ⟨CoreToFullSsa.blockPc after baseAfter dst.val,
            (dstBlkS.params.val.zip s1.val).map (fun (d, a) => (CoreToFullSsa.slot afterEntry d, CoreToFullSsa.operand afterEntry a))⟩
          ⟨CoreToFullSsa.blockPc after baseAfter dst.val,
            (dstBlkS.params.val.zip s1.val).map (fun (d, a) => (CoreToFullSsa.slot afterEntry d, CoreToFullSsa.operand afterEntry a))⟩) := by
      change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some x => exec runtime target t x) = _
      rw [htgtCode]; rfl
    rw [htgt]
    change StrictMatchStep (step runtime source) related s
      (execEdge runtime t
        ⟨CoreToFullSsa.blockPc after baseAfter dst.val,
          (dstBlkS.params.val.zip s1.val).map (fun (d, a) => (CoreToFullSsa.slot afterEntry d, CoreToFullSsa.operand afterEntry a))⟩)
    unfold execEdge
    have hzipMapM : ∀ (entry : List ssa.ValId) (regs : RegFile) (ps argsL : List ssa.ValId),
        ps.length = argsL.length →
        ((ps.zip argsL).map (fun (d, a) => (CoreToFullSsa.slot entry d, CoreToFullSsa.operand entry a))).mapM
          (fun (d, o) => (o.read regs).map (d, ·)) =
        ((argsL.map (CoreToFullSsa.operand entry)).mapM (Operand.read regs)).map
          (fun vs => (ps.map (CoreToFullSsa.slot entry)).zip vs) := by
      intro entry regs ps argsL hEq
      induction ps generalizing argsL with
      | nil => cases argsL with | nil => rfl | cons _ _ => cases hEq
      | cons p ps ih =>
        cases argsL with
        | nil => cases hEq
        | cons a argsL =>
          simp only [List.zip_cons_cons, List.map_cons, List.mapM_cons]
          cases hread : (CoreToFullSsa.operand entry a).read regs with
          | none => rfl
          | some v =>
            simp only [Option.map_some]
            rw [ih argsL (Nat.succ.inj hEq)]
            cases (argsL.map (CoreToFullSsa.operand entry)).mapM (Operand.read regs) <;> rfl
    rw [hzipMapM afterEntry t.frame.regs dstBlkS.params.val s1.val hlenT]
    cases hreadT : (s1.val.map (CoreToFullSsa.operand afterEntry)).mapM (Operand.read t.frame.regs) with
    | none => trivial
    | some vals =>
      have hreadS : (args.val.map (CoreToFullSsa.operand beforeEntry)).mapM (Operand.read s.frame.regs) = some vals :=
        hargsEq.trans hreadT
      have hvalsLen : vals.length = dstBlkS.params.val.length := by
        have hmapLen : ∀ (l : List Operand) (vs : List FullVal),
            l.mapM (Operand.read t.frame.regs) = some vs → vs.length = l.length := by
          intro l
          induction l with
          | nil => intro vs hv; cases Option.some.inj hv; rfl
          | cons o os ih =>
            intro vs hv
            simp only [List.mapM_cons] at hv
            cases h1 : o.read t.frame.regs with
            | none => rw [h1] at hv; cases hv
            | some v =>
              cases h2 : os.mapM (Operand.read t.frame.regs) with
              | none => simp [h1, h2] at hv
              | some vs' =>
                simp [h1, h2] at hv
                subst vs
                simp [ih vs' h2]
        have hm := hmapLen _ vals hreadT
        rw [List.length_map] at hm; omega
      simp only [Option.map_some]
      obtain ⟨trS, hjS, hevS⟩ := jump_step_eq runtime
        (s.withRegs (((dstBlkS.params.val.map (CoreToFullSsa.slot beforeEntry)).zip vals).foldl
          (fun regs (slot, v) => regs.write slot v) s.frame.regs))
        (CoreToFullSsa.blockPc before baseBefore dst.val)
      obtain ⟨trT, hjT, hevT⟩ := jump_step_eq runtime
        (t.withRegs (((dstBlkS.params.val.map (CoreToFullSsa.slot afterEntry)).zip vals).foldl
          (fun regs (slot, v) => regs.write slot v) t.frame.regs))
        (CoreToFullSsa.blockPc after baseAfter dst.val)
      have hstepS : step runtime source s =
          .next trS (startFailureState runtime
            (s.withRegs (((dstBlkS.params.val.map (CoreToFullSsa.slot beforeEntry)).zip vals).foldl
              (fun regs (slot, v) => regs.write slot v) s.frame.regs))
            (CoreToFullSsa.blockPc before baseBefore dst.val)) := by
        rw [hsrc]
        change execEdge runtime s
          ⟨CoreToFullSsa.blockPc before baseBefore dst.val,
            (dstBlkS.params.val.zip args.val).map (fun (d, a) => (CoreToFullSsa.slot beforeEntry d, CoreToFullSsa.operand beforeEntry a))⟩ = _
        unfold execEdge
        rw [hzipMapM beforeEntry s.frame.regs dstBlkS.params.val args.val hlen, hreadS]
        exact hjS
      rw [hjT]
      exact StrictMatchStep.of_one_step hstepS (by simp [hevS, hevT]) (hjumpRel vals hvalsLen hreadS)
  · simp [hlen, Option.bind_eq_bind] at hprojS

/-- **Constructive `Site.retained` discharge for `Return` terminators** under real
`apply_subst` (`m ↦ c`) and independent relocated PCs: `SoleUseAtStart` guarantees `vals`
does not read `edit.parameter`, so `ValuesExceptParam` proves the source and substituted
target return values are identical. -/
theorem Site.retained_of_soleUse_return {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    {related : State World → State World → Prop} {s t : State World}
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {localBefore localAfter : ssa.FuncId → Option Nat}
    {linkBefore linkAfter : CoreToFullSsa.Link}
    {b : Nat} {blk : ssa.SsaBlock} {retIds : Specret.Values}
    {tm' : ssa.SsaTerm} {us : Specret.Values} {ftS ftT : Term} {exempt : ssa.ValId → Prop}
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (hblk : before.blocks.val[b]? = some blk)
    (hterm : blk.term = .Return retIds)
    (huses : opt.ir.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok us)
    (hsubst : opt.ir.term_subst_uses blk.term edit.rest = ok tm')
    (hprojS : CoreToFullSsa.term before baseBefore beforeEntry localBefore blk.term linkBefore = some ftS)
    (hprojT : CoreToFullSsa.term after baseAfter afterEntry localAfter tm' linkAfter = some ftT)
    (hsrcCode : CoreToFullSsa.codeAt source s = some (.control ftS))
    (htgtCode : CoreToFullSsa.codeAt target t = some (.control ftT))
    (hvals : ValuesExcept edit.rest exempt beforeEntry afterEntry s.frame.regs t.frame.regs)
    (hexempt : ∀ u ∈ us.val, u ≠ edit.parameter → ¬ exempt u)
    (hretRel : ∀ vals : List FullVal,
      step runtime source s = returnValues s vals →
      StrictMatchStep (step runtime source) related s (returnValues t vals)) :
    StrictMatchStep (step runtime source) related s (step runtime target t) := by
  have hnotMem : edit.parameter ∉ us.val := (hsole b blk hblk).1 us huses
  have hnotEx : ∀ u ∈ us.val, ¬ exempt u := fun u hu => hexempt u hu (fun heq => hnotMem (heq ▸ hu))
  rw [hterm] at huses hsubst hprojS
  have happ := FactOperands.append_uses huses
  rw [vec_new_val_nil, List.nil_append, BeamcProofs.Ssa.deref_val] at happ
  rw [happ] at hnotEx
  simp only [opt.ir.term_subst_uses, alloc.vec.Vec.deref_mut, lift, bind_ok] at hsubst
  obtain ⟨s1, hs1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
  cases Result.ok_injective hsubst
  have hargsEq := hvals.read_operands hnotEx hs1
  simp only [CoreToFullSsa.term, Option.some.injEq] at hprojS hprojT
  subst ftS; subst ftT
  have hsrc : step runtime source s = execTerm runtime source s (.retMany (retIds.val.map (CoreToFullSsa.operand beforeEntry))) := by
    change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some x => exec runtime source s x) = _
    rw [hsrcCode]; rfl
  have htgt : step runtime target t = execTerm runtime target t (.retMany (s1.val.map (CoreToFullSsa.operand afterEntry))) := by
    change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some x => exec runtime target t x) = _
    rw [htgtCode]; rfl
  rw [htgt]; simp only [execTerm]
  cases hreadT : (s1.val.map (CoreToFullSsa.operand afterEntry)).mapM (Operand.read t.frame.regs) with
  | none => trivial
  | some vals =>
    have hreadS : (retIds.val.map (CoreToFullSsa.operand beforeEntry)).mapM (Operand.read s.frame.regs) = some vals :=
      hargsEq.trans hreadT
    exact hretRel vals (by rw [hsrc]; simp [execTerm, hreadS])

private theorem vec_push_val {α : Type _} {v out : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = ok out) : out.val = v.val ++ [x] :=
  BeamcProofs.Ssa.push_ok v x out h

private theorem edge_zipMapM (entry : List ssa.ValId) (regs : RegFile)
    (ps argsL : List ssa.ValId) (hEq : ps.length = argsL.length) :
    ((ps.zip argsL).map (fun (d, a) => (CoreToFullSsa.slot entry d, CoreToFullSsa.operand entry a))).mapM
      (fun (d, o) => (o.read regs).map (d, ·)) =
    ((argsL.map (CoreToFullSsa.operand entry)).mapM (Operand.read regs)).map
      (fun vs => (ps.map (CoreToFullSsa.slot entry)).zip vs) := by
  induction ps generalizing argsL with
  | nil => cases argsL with | nil => rfl | cons _ _ => cases hEq
  | cons p ps ih =>
    cases argsL with
    | nil => cases hEq
    | cons a argsL =>
      simp only [List.zip_cons_cons, List.map_cons, List.mapM_cons]
      cases hread : (CoreToFullSsa.operand entry a).read regs with
      | none => rfl
      | some v =>
        simp only [Option.map_some]
        rw [ih argsL (Nat.succ.inj hEq)]
        cases (argsL.map (CoreToFullSsa.operand entry)).mapM (Operand.read regs) <;> rfl

private theorem mapM_read_length (regs : RegFile) (l : List Operand) (vs : List FullVal)
    (hv : l.mapM (Operand.read regs) = some vs) : vs.length = l.length := by
  induction l generalizing vs with
  | nil => cases Option.some.inj hv; rfl
  | cons o os ih =>
    simp only [List.mapM_cons] at hv
    cases h1 : o.read regs with
    | none => rw [h1] at hv; cases hv
    | some v =>
      cases h2 : os.mapM (Operand.read regs) with
      | none => simp [h1, h2] at hv
      | some vs' =>
        simp [h1, h2] at hv
        subst vs
        simp [ih vs' h2]

/-- **Constructive `Site.retained` discharge for `Branch` terminators** under real
`apply_subst` (`m ↦ c`) and independent relocated PCs: `SoleUseAtStart` guarantees none
of `cond`, `yesArgs`, `noArgs` reads `edit.parameter`, so `ValuesExceptParam` proves the
branch condition and both edge argument lists evaluate identically. -/
theorem Site.retained_of_soleUse_branch {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    {related : State World → State World → Prop} {s t : State World}
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {localBefore localAfter : ssa.FuncId → Option Nat}
    {linkBefore linkAfter : CoreToFullSsa.Link}
    {b : Nat} {blk : ssa.SsaBlock} {cond : ssa.ValId}
    {yes no : ssa.BlockId} {yesArgs noArgs : Specret.Values}
    {tm' : ssa.SsaTerm} {us : Specret.Values} {ftS ftT : Term}
    {yesBlkS yesBlkT noBlkS noBlkT : ssa.SsaBlock} {exempt : ssa.ValId → Prop}
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (hblk : before.blocks.val[b]? = some blk)
    (hterm : blk.term = .Branch cond yes yesArgs no noArgs)
    (huses : opt.ir.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok us)
    (hsubst : opt.ir.term_subst_uses blk.term edit.rest = ok tm')
    (hprojS : CoreToFullSsa.term before baseBefore beforeEntry localBefore blk.term linkBefore = some ftS)
    (hprojT : CoreToFullSsa.term after baseAfter afterEntry localAfter tm' linkAfter = some ftT)
    (hsrcCode : CoreToFullSsa.codeAt source s = some (.control ftS))
    (htgtCode : CoreToFullSsa.codeAt target t = some (.control ftT))
    (hyesS : before.blocks.val[yes.val]? = some yesBlkS)
    (hyesT : after.blocks.val[yes.val]? = some yesBlkT)
    (hyesParams : yesBlkT.params = yesBlkS.params)
    (hnoS : before.blocks.val[no.val]? = some noBlkS)
    (hnoT : after.blocks.val[no.val]? = some noBlkT)
    (hnoParams : noBlkT.params = noBlkS.params)
    (hvals : ValuesExcept edit.rest exempt beforeEntry afterEntry s.frame.regs t.frame.regs)
    (hexempt : ∀ u ∈ us.val, u ≠ edit.parameter → ¬ exempt u)
    (hyesRel : ∀ vals : List FullVal,
      vals.length = yesBlkS.params.val.length →
      (yesArgs.val.map (CoreToFullSsa.operand beforeEntry)).mapM (Operand.read s.frame.regs) = some vals →
      related
        (startFailureState runtime
          (s.withRegs (((yesBlkS.params.val.map (CoreToFullSsa.slot beforeEntry)).zip vals).foldl
            (fun regs (slot, v) => regs.write slot v) s.frame.regs))
          (CoreToFullSsa.blockPc before baseBefore yes.val))
        (startFailureState runtime
          (t.withRegs (((yesBlkS.params.val.map (CoreToFullSsa.slot afterEntry)).zip vals).foldl
            (fun regs (slot, v) => regs.write slot v) t.frame.regs))
          (CoreToFullSsa.blockPc after baseAfter yes.val)))
    (hnoRel : ∀ vals : List FullVal,
      vals.length = noBlkS.params.val.length →
      (noArgs.val.map (CoreToFullSsa.operand beforeEntry)).mapM (Operand.read s.frame.regs) = some vals →
      related
        (startFailureState runtime
          (s.withRegs (((noBlkS.params.val.map (CoreToFullSsa.slot beforeEntry)).zip vals).foldl
            (fun regs (slot, v) => regs.write slot v) s.frame.regs))
          (CoreToFullSsa.blockPc before baseBefore no.val))
        (startFailureState runtime
          (t.withRegs (((noBlkS.params.val.map (CoreToFullSsa.slot afterEntry)).zip vals).foldl
            (fun regs (slot, v) => regs.write slot v) t.frame.regs))
          (CoreToFullSsa.blockPc after baseAfter no.val))) :
    StrictMatchStep (step runtime source) related s (step runtime target t) := by
  have hnotMem : edit.parameter ∉ us.val := (hsole b blk hblk).1 us huses
  have hnotEx : ∀ u ∈ us.val, ¬ exempt u := fun u hu => hexempt u hu (fun heq => hnotMem (heq ▸ hu))
  rw [hterm] at huses hsubst hprojS
  simp only [opt.ir.term_uses] at huses
  obtain ⟨u1, hu1, huses⟩ := (bind_eq_ok _ _ _).mp huses
  obtain ⟨u2, hu2, huses⟩ := (bind_eq_ok _ _ _).mp huses
  have hu1v := vec_push_val hu1
  have hu2v := FactOperands.append_uses hu2
  have hu3v := FactOperands.append_uses huses
  rw [vec_new_val_nil, List.nil_append] at hu1v
  rw [hu1v, BeamcProofs.Ssa.deref_val] at hu2v
  rw [hu2v, BeamcProofs.Ssa.deref_val] at hu3v
  rw [hu3v] at hnotEx
  have hcondNe : ¬ exempt cond := hnotEx cond (by simp)
  have hyesNot : ∀ u ∈ yesArgs.val, ¬ exempt u := fun u hmem => hnotEx u (by simp [hmem])
  have hnoNot : ∀ u ∈ noArgs.val, ¬ exempt u := fun u hmem => hnotEx u (by simp [hmem])
  simp only [opt.ir.term_subst_uses, alloc.vec.Vec.deref_mut, lift, bind_ok] at hsubst
  obtain ⟨cond1, hcond1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
  obtain ⟨ys1, hys1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
  obtain ⟨ns1, hns1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
  cases Result.ok_injective hsubst
  have hcondEq := hvals.read_replacement hcondNe hcond1
  have hysEq := hvals.read_operands hyesNot hys1
  have hnsEq := hvals.read_operands hnoNot hns1
  simp only [CoreToFullSsa.term, CoreToFullSsa.edge, hyesS, hyesT, hnoS, hnoT] at hprojS hprojT
  have hysLenEq : ys1.val.length = yesArgs.val.length := by
    rw [RewriteSubst.operand_rows hys1, List.length_map]; rfl
  have hnsLenEq : ns1.val.length = noArgs.val.length := by
    rw [RewriteSubst.operand_rows hns1, List.length_map]; rfl
  have hysLenEqV : (({ slice := ys1 } : alloc.vec.Vec ssa.ValId).val).length = yesArgs.val.length := hysLenEq
  have hnsLenEqV : (({ slice := ns1 } : alloc.vec.Vec ssa.ValId).val).length = noArgs.val.length := hnsLenEq
  by_cases hlenY : yesBlkS.params.val.length = yesArgs.val.length
  · by_cases hlenN : noBlkS.params.val.length = noArgs.val.length
    · have hlenYT : yesBlkS.params.val.length = ys1.val.length := hlenY.trans hysLenEq.symm
      have hlenNT : noBlkS.params.val.length = ns1.val.length := hlenN.trans hnsLenEq.symm
      simp [hlenY, hlenN, hysLenEqV, hnsLenEqV, hyesParams, hnoParams] at hprojS hprojT
      subst ftS; subst ftT
      have hsrc : step runtime source s = execTerm runtime source s
          (.condBr (CoreToFullSsa.operand beforeEntry cond)
            ⟨CoreToFullSsa.blockPc before baseBefore yes.val,
              (yesBlkS.params.val.zip yesArgs.val).map (fun (d, a) => (CoreToFullSsa.slot beforeEntry d, CoreToFullSsa.operand beforeEntry a))⟩
            ⟨CoreToFullSsa.blockPc before baseBefore no.val,
              (noBlkS.params.val.zip noArgs.val).map (fun (d, a) => (CoreToFullSsa.slot beforeEntry d, CoreToFullSsa.operand beforeEntry a))⟩) := by
        change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some x => exec runtime source s x) = _
        rw [hsrcCode]; rfl
      have htgt : step runtime target t = execTerm runtime target t
          (.condBr (CoreToFullSsa.operand afterEntry cond1)
            ⟨CoreToFullSsa.blockPc after baseAfter yes.val,
              (yesBlkS.params.val.zip ys1.val).map (fun (d, a) => (CoreToFullSsa.slot afterEntry d, CoreToFullSsa.operand afterEntry a))⟩
            ⟨CoreToFullSsa.blockPc after baseAfter no.val,
              (noBlkS.params.val.zip ns1.val).map (fun (d, a) => (CoreToFullSsa.slot afterEntry d, CoreToFullSsa.operand afterEntry a))⟩) := by
        change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some x => exec runtime target t x) = _
        rw [htgtCode]; rfl
      rw [htgt]; simp only [execTerm]
      cases hcondT : (CoreToFullSsa.operand afterEntry cond1).read t.frame.regs with
      | none => trivial
      | some cv =>
        cases cv with
        | bool bv =>
          have hcondS : (CoreToFullSsa.operand beforeEntry cond).read s.frame.regs = some (.bool bv) :=
            hcondEq.trans hcondT
          cases bv with
          | true =>
            simp only [↓reduceIte, execEdge]
            rw [edge_zipMapM afterEntry t.frame.regs yesBlkS.params.val ys1.val hlenYT]
            cases hreadT : (ys1.val.map (CoreToFullSsa.operand afterEntry)).mapM (Operand.read t.frame.regs) with
            | none => trivial
            | some vals =>
              have hreadS : (yesArgs.val.map (CoreToFullSsa.operand beforeEntry)).mapM (Operand.read s.frame.regs) = some vals :=
                hysEq.trans hreadT
              have hvalsLen : vals.length = yesBlkS.params.val.length := by
                have hm := mapM_read_length t.frame.regs _ vals hreadT
                rw [List.length_map] at hm; omega
              simp only [Option.map_some]
              obtain ⟨trS, hjS, hevS⟩ := jump_step_eq runtime
                (s.withRegs (((yesBlkS.params.val.map (CoreToFullSsa.slot beforeEntry)).zip vals).foldl
                  (fun regs (slot, v) => regs.write slot v) s.frame.regs))
                (CoreToFullSsa.blockPc before baseBefore yes.val)
              obtain ⟨trT, hjT, hevT⟩ := jump_step_eq runtime
                (t.withRegs (((yesBlkS.params.val.map (CoreToFullSsa.slot afterEntry)).zip vals).foldl
                  (fun regs (slot, v) => regs.write slot v) t.frame.regs))
                (CoreToFullSsa.blockPc after baseAfter yes.val)
              have hstepS : step runtime source s =
                  .next trS (startFailureState runtime
                    (s.withRegs (((yesBlkS.params.val.map (CoreToFullSsa.slot beforeEntry)).zip vals).foldl
                      (fun regs (slot, v) => regs.write slot v) s.frame.regs))
                    (CoreToFullSsa.blockPc before baseBefore yes.val)) := by
                rw [hsrc]; simp only [execTerm, hcondS, ↓reduceIte, execEdge]
                rw [edge_zipMapM beforeEntry s.frame.regs yesBlkS.params.val yesArgs.val hlenY, hreadS]
                exact hjS
              rw [hjT]
              exact StrictMatchStep.of_one_step hstepS (by simp [hevS, hevT]) (hyesRel vals hvalsLen hreadS)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, execEdge]
            rw [edge_zipMapM afterEntry t.frame.regs noBlkS.params.val ns1.val hlenNT]
            cases hreadT : (ns1.val.map (CoreToFullSsa.operand afterEntry)).mapM (Operand.read t.frame.regs) with
            | none => trivial
            | some vals =>
              have hreadS : (noArgs.val.map (CoreToFullSsa.operand beforeEntry)).mapM (Operand.read s.frame.regs) = some vals :=
                hnsEq.trans hreadT
              have hvalsLen : vals.length = noBlkS.params.val.length := by
                have hm := mapM_read_length t.frame.regs _ vals hreadT
                rw [List.length_map] at hm; omega
              simp only [Option.map_some]
              obtain ⟨trS, hjS, hevS⟩ := jump_step_eq runtime
                (s.withRegs (((noBlkS.params.val.map (CoreToFullSsa.slot beforeEntry)).zip vals).foldl
                  (fun regs (slot, v) => regs.write slot v) s.frame.regs))
                (CoreToFullSsa.blockPc before baseBefore no.val)
              obtain ⟨trT, hjT, hevT⟩ := jump_step_eq runtime
                (t.withRegs (((noBlkS.params.val.map (CoreToFullSsa.slot afterEntry)).zip vals).foldl
                  (fun regs (slot, v) => regs.write slot v) t.frame.regs))
                (CoreToFullSsa.blockPc after baseAfter no.val)
              have hstepS : step runtime source s =
                  .next trS (startFailureState runtime
                    (s.withRegs (((noBlkS.params.val.map (CoreToFullSsa.slot beforeEntry)).zip vals).foldl
                      (fun regs (slot, v) => regs.write slot v) s.frame.regs))
                    (CoreToFullSsa.blockPc before baseBefore no.val)) := by
                rw [hsrc]; simp only [execTerm, hcondS, Bool.false_eq_true, ↓reduceIte, execEdge]
                rw [edge_zipMapM beforeEntry s.frame.regs noBlkS.params.val noArgs.val hlenN, hreadS]
                exact hjS
              rw [hjT]
              exact StrictMatchStep.of_one_step hstepS (by simp [hevS, hevT]) (hnoRel vals hvalsLen hreadS)
        | _ => trivial
    · simp [hlenY, hlenN, Option.bind_eq_bind] at hprojS
  · simp [hlenY, Option.bind_eq_bind] at hprojS

/-- **Constructive `Site.retained` discharge for `TailCallDirect` (boxed direct call) terminators**
under real `apply_subst` (`m ↦ c`) and independent relocated PCs. -/
theorem Site.retained_of_soleUse_tailCallDirect {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    {related : State World → State World → Prop} {s t : State World}
    {beforeEntry afterEntry : List ssa.ValId}
    {b : Nat} {blk : ssa.SsaBlock} {callee : ssa.FuncId} {args : Specret.Values}
    {tm' : ssa.SsaTerm} {us : Specret.Values} {pcS pcT : Nat} {exempt : ssa.ValId → Prop}
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (hblk : before.blocks.val[b]? = some blk)
    (hterm : blk.term = .TailCallDirect callee args)
    (huses : opt.ir.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok us)
    (hsubst : opt.ir.term_subst_uses blk.term edit.rest = ok tm')
    (hsrcCode : CoreToFullSsa.codeAt source s =
      some (.control (.callDirect pcS (args.val.map (CoreToFullSsa.operand beforeEntry)) .tail)))
    (htgtCode : ∀ s1 : Slice ssa.ValId, tm' = .TailCallDirect callee { slice := s1 } →
      CoreToFullSsa.codeAt target t =
        some (.control (.callDirect pcT (s1.val.map (CoreToFullSsa.operand afterEntry)) .tail)))
    (hvals : ValuesExcept edit.rest exempt beforeEntry afterEntry s.frame.regs t.frame.regs)
    (hexempt : ∀ u ∈ us.val, u ≠ edit.parameter → ¬ exempt u)
    (hcallRel : ∀ vals : List FullVal,
      step runtime source s = callLocal runtime s pcS vals .tail →
      StrictMatchStep (step runtime source) related s (callLocal runtime t pcT vals .tail)) :
    StrictMatchStep (step runtime source) related s (step runtime target t) := by
  have hnotMem : edit.parameter ∉ us.val := (hsole b blk hblk).1 us huses
  have hnotEx : ∀ u ∈ us.val, ¬ exempt u := fun u hu => hexempt u hu (fun heq => hnotMem (heq ▸ hu))
  rw [hterm] at huses hsubst
  have happ := FactOperands.append_uses huses
  rw [vec_new_val_nil, List.nil_append, BeamcProofs.Ssa.deref_val] at happ
  rw [happ] at hnotEx
  simp only [opt.ir.term_subst_uses, alloc.vec.Vec.deref_mut, lift, bind_ok] at hsubst
  obtain ⟨s1, hs1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
  have htm' : tm' = .TailCallDirect callee { slice := s1 } := (Result.ok_injective hsubst).symm
  have hargsEq := hvals.read_operands hnotEx hs1
  have hsrc : step runtime source s = execTerm runtime source s
      (.callDirect pcS (args.val.map (CoreToFullSsa.operand beforeEntry)) .tail) := by
    change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some x => exec runtime source s x) = _
    rw [hsrcCode]; rfl
  have htgt : step runtime target t = execTerm runtime target t
      (.callDirect pcT (s1.val.map (CoreToFullSsa.operand afterEntry)) .tail) := by
    change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some x => exec runtime target t x) = _
    rw [htgtCode s1 htm']; rfl
  rw [htgt]; simp only [execTerm]
  cases hreadT : (s1.val.map (CoreToFullSsa.operand afterEntry)).mapM (Operand.read t.frame.regs) with
  | none => trivial
  | some vals =>
    have hreadS : (args.val.map (CoreToFullSsa.operand beforeEntry)).mapM (Operand.read s.frame.regs) = some vals :=
      hargsEq.trans hreadT
    exact hcallRel vals (by rw [hsrc]; simp only [execTerm, hreadS])

/-- **Constructive `Site.retained` discharge for `TailCallDirect` (unboxed worker call) terminators**
under real `apply_subst` (`m ↦ c`) and independent relocated PCs. -/
theorem Site.retained_of_soleUse_tailCallWorker {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    {related : State World → State World → Prop} {s t : State World}
    {beforeEntry afterEntry : List ssa.ValId}
    {b : Nat} {blk : ssa.SsaBlock} {callee : ssa.FuncId} {args : Specret.Values}
    {tm' : ssa.SsaTerm} {us : Specret.Values} {pcS pcT : Nat} {params : List CallRep}
    {exempt : ssa.ValId → Prop}
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (hblk : before.blocks.val[b]? = some blk)
    (hterm : blk.term = .TailCallDirect callee args)
    (huses : opt.ir.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok us)
    (hsubst : opt.ir.term_subst_uses blk.term edit.rest = ok tm')
    (hsrcCode : CoreToFullSsa.codeAt source s =
      some (.control (.callWorker pcS params (args.val.map (CoreToFullSsa.operand beforeEntry)) .tail)))
    (htgtCode : ∀ s1 : Slice ssa.ValId, tm' = .TailCallDirect callee { slice := s1 } →
      CoreToFullSsa.codeAt target t =
        some (.control (.callWorker pcT params (s1.val.map (CoreToFullSsa.operand afterEntry)) .tail)))
    (hvals : ValuesExcept edit.rest exempt beforeEntry afterEntry s.frame.regs t.frame.regs)
    (hexempt : ∀ u ∈ us.val, u ≠ edit.parameter → ¬ exempt u)
    (hcallRel : ∀ vals : List FullVal,
      CallRep.acceptsAll params vals = true →
      step runtime source s = callLocal runtime s pcS vals .tail →
      StrictMatchStep (step runtime source) related s (callLocal runtime t pcT vals .tail)) :
    StrictMatchStep (step runtime source) related s (step runtime target t) := by
  have hnotMem : edit.parameter ∉ us.val := (hsole b blk hblk).1 us huses
  have hnotEx : ∀ u ∈ us.val, ¬ exempt u := fun u hu => hexempt u hu (fun heq => hnotMem (heq ▸ hu))
  rw [hterm] at huses hsubst
  have happ := FactOperands.append_uses huses
  rw [vec_new_val_nil, List.nil_append, BeamcProofs.Ssa.deref_val] at happ
  rw [happ] at hnotEx
  simp only [opt.ir.term_subst_uses, alloc.vec.Vec.deref_mut, lift, bind_ok] at hsubst
  obtain ⟨s1, hs1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
  have htm' : tm' = .TailCallDirect callee { slice := s1 } := (Result.ok_injective hsubst).symm
  have hargsEq := hvals.read_operands hnotEx hs1
  have hsrc : step runtime source s = execTerm runtime source s
      (.callWorker pcS params (args.val.map (CoreToFullSsa.operand beforeEntry)) .tail) := by
    change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some x => exec runtime source s x) = _
    rw [hsrcCode]; rfl
  have htgt : step runtime target t = execTerm runtime target t
      (.callWorker pcT params (s1.val.map (CoreToFullSsa.operand afterEntry)) .tail) := by
    change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some x => exec runtime target t x) = _
    rw [htgtCode s1 htm']; rfl
  rw [htgt]; simp only [execTerm]
  cases hreadT : (s1.val.map (CoreToFullSsa.operand afterEntry)).mapM (Operand.read t.frame.regs) with
  | none => trivial
  | some vals =>
    have hreadS : (args.val.map (CoreToFullSsa.operand beforeEntry)).mapM (Operand.read s.frame.regs) = some vals :=
      hargsEq.trans hreadT
    by_cases hacc : CallRep.acceptsAll params vals = true
    · simp only [hacc, ↓reduceIte]
      exact hcallRel vals hacc (by rw [hsrc]; simp only [execTerm, hreadS, hacc, ↓reduceIte])
    · simp only [hacc, Bool.false_eq_true, ↓reduceIte]; trivial

/-- **Constructive `Site.retained` discharge for `TailCallBif` terminators** under real
`apply_subst` (`m ↦ c`) and independent relocated PCs. -/
theorem Site.retained_of_soleUse_tailCallBif {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    {related : State World → State World → Prop} {s t : State World}
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {localBefore localAfter : ssa.FuncId → Option Nat}
    {linkBefore linkAfter : CoreToFullSsa.Link}
    {b : Nat} {blk : ssa.SsaBlock} {modAtom funAtom : U32} {args : Specret.Values}
    {tm' : ssa.SsaTerm} {us : Specret.Values} {ftS ftT : Term} {exempt : ssa.ValId → Prop}
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (hblk : before.blocks.val[b]? = some blk)
    (hterm : blk.term = .TailCallBif modAtom funAtom args)
    (huses : opt.ir.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok us)
    (hsubst : opt.ir.term_subst_uses blk.term edit.rest = ok tm')
    (hprojS : CoreToFullSsa.term before baseBefore beforeEntry localBefore blk.term linkBefore = some ftS)
    (hprojT : CoreToFullSsa.term after baseAfter afterEntry localAfter tm' linkAfter = some ftT)
    (hsrcCode : CoreToFullSsa.codeAt source s = some (.control ftS))
    (htgtCode : CoreToFullSsa.codeAt target t = some (.control ftT))
    (hvals : ValuesExcept edit.rest exempt beforeEntry afterEntry s.frame.regs t.frame.regs)
    (hexempt : ∀ u ∈ us.val, u ≠ edit.parameter → ¬ exempt u)
    (hcallRel : ∀ vals : List FullVal,
      step runtime source s = callExt runtime source.exports source.funs s modAtom.val funAtom.val vals .tail →
      StrictMatchStep (step runtime source) related s (callExt runtime target.exports target.funs t modAtom.val funAtom.val vals .tail)) :
    StrictMatchStep (step runtime source) related s (step runtime target t) := by
  have hnotMem : edit.parameter ∉ us.val := (hsole b blk hblk).1 us huses
  have hnotEx : ∀ u ∈ us.val, ¬ exempt u := fun u hu => hexempt u hu (fun heq => hnotMem (heq ▸ hu))
  rw [hterm] at huses hsubst hprojS
  have happ := FactOperands.append_uses huses
  rw [vec_new_val_nil, List.nil_append, BeamcProofs.Ssa.deref_val] at happ
  rw [happ] at hnotEx
  simp only [opt.ir.term_subst_uses, alloc.vec.Vec.deref_mut, lift, bind_ok] at hsubst
  obtain ⟨s1, hs1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
  cases Result.ok_injective hsubst
  have hargsEq := hvals.read_operands hnotEx hs1
  simp only [CoreToFullSsa.term, Option.some.injEq] at hprojS hprojT
  subst ftS; subst ftT
  have hsrc : step runtime source s = execTerm runtime source s
      (.callImport modAtom.val funAtom.val (args.val.map (CoreToFullSsa.operand beforeEntry)) .tail) := by
    change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some x => exec runtime source s x) = _
    rw [hsrcCode]; rfl
  have htgt : step runtime target t = execTerm runtime target t
      (.callImport modAtom.val funAtom.val (s1.val.map (CoreToFullSsa.operand afterEntry)) .tail) := by
    change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some x => exec runtime target t x) = _
    rw [htgtCode]; rfl
  rw [htgt]; simp only [execTerm]
  cases hreadT : (s1.val.map (CoreToFullSsa.operand afterEntry)).mapM (Operand.read t.frame.regs) with
  | none => trivial
  | some vals =>
    have hreadS : (args.val.map (CoreToFullSsa.operand beforeEntry)).mapM (Operand.read s.frame.regs) = some vals :=
      hargsEq.trans hreadT
    exact hcallRel vals (by rw [hsrc]; simp only [execTerm, hreadS])

/-- **Constructive `Site.retained` discharge for `TailCallFun` terminators** under real
`apply_subst` (`m ↦ c`) and independent relocated PCs. -/
theorem Site.retained_of_soleUse_tailCallFun {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    {related : State World → State World → Prop} {s t : State World}
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {localBefore localAfter : ssa.FuncId → Option Nat}
    {linkBefore linkAfter : CoreToFullSsa.Link}
    {b : Nat} {blk : ssa.SsaBlock} {funVal : ssa.ValId} {args : Specret.Values}
    {tm' : ssa.SsaTerm} {us : Specret.Values} {ftS ftT : Term} {exempt : ssa.ValId → Prop}
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (hblk : before.blocks.val[b]? = some blk)
    (hterm : blk.term = .TailCallFun funVal args)
    (huses : opt.ir.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok us)
    (hsubst : opt.ir.term_subst_uses blk.term edit.rest = ok tm')
    (hprojS : CoreToFullSsa.term before baseBefore beforeEntry localBefore blk.term linkBefore = some ftS)
    (hprojT : CoreToFullSsa.term after baseAfter afterEntry localAfter tm' linkAfter = some ftT)
    (hsrcCode : CoreToFullSsa.codeAt source s = some (.control ftS))
    (htgtCode : CoreToFullSsa.codeAt target t = some (.control ftT))
    (hvals : ValuesExcept edit.rest exempt beforeEntry afterEntry s.frame.regs t.frame.regs)
    (hexempt : ∀ u ∈ us.val, u ≠ edit.parameter → ¬ exempt u)
    (hcallRel : ∀ (fv : FullVal) (vals : List FullVal),
      step runtime source s = callFun runtime source.exports source.funs s fv vals .tail →
      StrictMatchStep (step runtime source) related s (callFun runtime target.exports target.funs t fv vals .tail)) :
    StrictMatchStep (step runtime source) related s (step runtime target t) := by
  have hnotMem : edit.parameter ∉ us.val := (hsole b blk hblk).1 us huses
  have hnotEx : ∀ u ∈ us.val, ¬ exempt u := fun u hu => hexempt u hu (fun heq => hnotMem (heq ▸ hu))
  rw [hterm] at huses hsubst hprojS
  simp only [opt.ir.term_uses] at huses
  obtain ⟨u1, hu1, huses⟩ := (bind_eq_ok _ _ _).mp huses
  have hu1v := vec_push_val hu1
  have hu2v := FactOperands.append_uses huses
  rw [vec_new_val_nil, List.nil_append] at hu1v
  rw [hu1v, BeamcProofs.Ssa.deref_val] at hu2v
  rw [hu2v] at hnotEx
  have hfunNe : ¬ exempt funVal := hnotEx funVal (by simp)
  have hargsNot : ∀ u ∈ args.val, ¬ exempt u := fun u hmem => hnotEx u (by simp [hmem])
  simp only [opt.ir.term_subst_uses, alloc.vec.Vec.deref_mut, lift, bind_ok] at hsubst
  obtain ⟨fun1, hfun1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
  obtain ⟨s1, hs1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
  cases Result.ok_injective hsubst
  have hfunEq := hvals.read_replacement hfunNe hfun1
  have hargsEq := hvals.read_operands hargsNot hs1
  simp only [CoreToFullSsa.term, Option.some.injEq] at hprojS hprojT
  subst ftS; subst ftT
  have hsrc : step runtime source s = execTerm runtime source s
      (.callClosure (CoreToFullSsa.operand beforeEntry funVal) (args.val.map (CoreToFullSsa.operand beforeEntry)) .tail) := by
    change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some x => exec runtime source s x) = _
    rw [hsrcCode]; rfl
  have htgt : step runtime target t = execTerm runtime target t
      (.callClosure (CoreToFullSsa.operand afterEntry fun1) (s1.val.map (CoreToFullSsa.operand afterEntry)) .tail) := by
    change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some x => exec runtime target t x) = _
    rw [htgtCode]; rfl
  rw [htgt]; simp only [execTerm]
  cases hfunT : (CoreToFullSsa.operand afterEntry fun1).read t.frame.regs with
  | none => trivial
  | some fv =>
    cases hreadT : (s1.val.map (CoreToFullSsa.operand afterEntry)).mapM (Operand.read t.frame.regs) with
    | none => trivial
    | some vals =>
      have hfunS := hfunEq.trans hfunT
      have hreadS : (args.val.map (CoreToFullSsa.operand beforeEntry)).mapM (Operand.read s.frame.regs) = some vals :=
        hargsEq.trans hreadT
      exact hcallRel fv vals (by rw [hsrc]; simp only [execTerm, hfunS, hreadS])

/-- **Constructive `Site.retained` discharge for `TailCallApply` terminators** under real
`apply_subst` (`m ↦ c`) and independent relocated PCs. -/
theorem Site.retained_of_soleUse_tailCallApply {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    {related : State World → State World → Prop} {s t : State World}
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {localBefore localAfter : ssa.FuncId → Option Nat}
    {linkBefore linkAfter : CoreToFullSsa.Link}
    {b : Nat} {blk : ssa.SsaBlock} {modVal funVal : ssa.ValId} {args : Specret.Values}
    {tm' : ssa.SsaTerm} {us : Specret.Values} {ftS ftT : Term} {exempt : ssa.ValId → Prop}
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (hblk : before.blocks.val[b]? = some blk)
    (hterm : blk.term = .TailCallApply modVal funVal args)
    (huses : opt.ir.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok us)
    (hsubst : opt.ir.term_subst_uses blk.term edit.rest = ok tm')
    (hprojS : CoreToFullSsa.term before baseBefore beforeEntry localBefore blk.term linkBefore = some ftS)
    (hprojT : CoreToFullSsa.term after baseAfter afterEntry localAfter tm' linkAfter = some ftT)
    (hsrcCode : CoreToFullSsa.codeAt source s = some (.control ftS))
    (htgtCode : CoreToFullSsa.codeAt target t = some (.control ftT))
    (hvals : ValuesExcept edit.rest exempt beforeEntry afterEntry s.frame.regs t.frame.regs)
    (hexempt : ∀ u ∈ us.val, u ≠ edit.parameter → ¬ exempt u)
    (hcallRel : ∀ (mv fv : FullVal) (vals : List FullVal),
      step runtime source s = apply runtime source.exports source.funs s mv fv vals .tail →
      StrictMatchStep (step runtime source) related s (apply runtime target.exports target.funs t mv fv vals .tail)) :
    StrictMatchStep (step runtime source) related s (step runtime target t) := by
  have hnotMem : edit.parameter ∉ us.val := (hsole b blk hblk).1 us huses
  have hnotEx : ∀ u ∈ us.val, ¬ exempt u := fun u hu => hexempt u hu (fun heq => hnotMem (heq ▸ hu))
  rw [hterm] at huses hsubst hprojS
  simp only [opt.ir.term_uses] at huses
  obtain ⟨u1, hu1, huses⟩ := (bind_eq_ok _ _ _).mp huses
  obtain ⟨u2, hu2, huses⟩ := (bind_eq_ok _ _ _).mp huses
  have hu1v := vec_push_val hu1
  have hu2v := vec_push_val hu2
  have hu3v := FactOperands.append_uses huses
  rw [vec_new_val_nil, List.nil_append] at hu1v
  rw [hu1v] at hu2v
  rw [hu2v, BeamcProofs.Ssa.deref_val] at hu3v
  rw [hu3v] at hnotEx
  have hmodNe : ¬ exempt modVal := hnotEx modVal (by simp)
  have hfunNe : ¬ exempt funVal := hnotEx funVal (by simp)
  have hargsNot : ∀ u ∈ args.val, ¬ exempt u := fun u hmem => hnotEx u (by simp [hmem])
  simp only [opt.ir.term_subst_uses, alloc.vec.Vec.deref_mut, lift, bind_ok] at hsubst
  obtain ⟨mod1, hmod1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
  obtain ⟨fun1, hfun1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
  obtain ⟨s1, hs1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
  cases Result.ok_injective hsubst
  have hmodEq := hvals.read_replacement hmodNe hmod1
  have hfunEq := hvals.read_replacement hfunNe hfun1
  have hargsEq := hvals.read_operands hargsNot hs1
  simp only [CoreToFullSsa.term, Option.some.injEq] at hprojS hprojT
  subst ftS; subst ftT
  have hsrc : step runtime source s = execTerm runtime source s
      (.callApply (CoreToFullSsa.operand beforeEntry modVal) (CoreToFullSsa.operand beforeEntry funVal)
        (args.val.map (CoreToFullSsa.operand beforeEntry)) .tail) := by
    change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some x => exec runtime source s x) = _
    rw [hsrcCode]; rfl
  have htgt : step runtime target t = execTerm runtime target t
      (.callApply (CoreToFullSsa.operand afterEntry mod1) (CoreToFullSsa.operand afterEntry fun1)
        (s1.val.map (CoreToFullSsa.operand afterEntry)) .tail) := by
    change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some x => exec runtime target t x) = _
    rw [htgtCode]; rfl
  rw [htgt]; simp only [execTerm]
  cases hmodT : (CoreToFullSsa.operand afterEntry mod1).read t.frame.regs with
  | none => trivial
  | some mv =>
    cases hfunT : (CoreToFullSsa.operand afterEntry fun1).read t.frame.regs with
    | none => trivial
    | some fv =>
      cases hreadT : (s1.val.map (CoreToFullSsa.operand afterEntry)).mapM (Operand.read t.frame.regs) with
      | none => trivial
      | some vals =>
        have hmodS := hmodEq.trans hmodT
        have hfunS := hfunEq.trans hfunT
        have hreadS : (args.val.map (CoreToFullSsa.operand beforeEntry)).mapM (Operand.read s.frame.regs) = some vals :=
          hargsEq.trans hreadT
        exact hcallRel mv fv vals (by rw [hsrc]; simp only [execTerm, hmodS, hfunS, hreadS])

/-- **Constructive `Site.retained` discharge for `Unreachable` terminators** under real
`apply_subst` (`m ↦ c`) and independent relocated PCs. -/
theorem Site.retained_of_soleUse_unreachable {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    {related : State World → State World → Prop} {s t : State World}
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {localBefore localAfter : ssa.FuncId → Option Nat}
    {linkBefore linkAfter : CoreToFullSsa.Link}
    {blk : ssa.SsaBlock} {tm' : ssa.SsaTerm} {ftS ftT : Term}
    (hterm : blk.term = .Unreachable)
    (hsubst : opt.ir.term_subst_uses blk.term edit.rest = ok tm')
    (hprojS : CoreToFullSsa.term before baseBefore beforeEntry localBefore blk.term linkBefore = some ftS)
    (hprojT : CoreToFullSsa.term after baseAfter afterEntry localAfter tm' linkAfter = some ftT)
    (hsrcCode : CoreToFullSsa.codeAt source s = some (.control ftS))
    (htgtCode : CoreToFullSsa.codeAt target t = some (.control ftT))
    (hparam0 : (Operand.param 0).read s.frame.regs = (Operand.param 0).read t.frame.regs)
    (hretRel : ∀ v : FullVal,
      step runtime source s = returnValue s v →
      StrictMatchStep (step runtime source) related s (returnValue t v)) :
    StrictMatchStep (step runtime source) related s (step runtime target t) := by
  rw [hterm] at hsubst hprojS
  simp only [opt.ir.term_subst_uses] at hsubst
  cases Result.ok_injective hsubst
  simp only [CoreToFullSsa.term, Option.some.injEq] at hprojS hprojT
  subst ftS; subst ftT
  have hsrc : step runtime source s = execTerm runtime source s (.ret (.param 0)) := by
    change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some x => exec runtime source s x) = _
    rw [hsrcCode]; rfl
  have htgt : step runtime target t = execTerm runtime target t (.ret (.param 0)) := by
    change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some x => exec runtime target t x) = _
    rw [htgtCode]; rfl
  rw [htgt]; simp only [execTerm]
  cases hrT : (Operand.param 0).read t.frame.regs with
  | none => trivial
  | some v =>
    have hrS : (Operand.param 0).read s.frame.regs = some v := hparam0.trans hrT
    exact hretRel v (by rw [hsrc]; simp only [execTerm, hrS])

/-- **Constructive `Site.retained` discharge for `TailCallDirect` (cross-module `.callImport`)
terminators** under real `apply_subst` (`m ↦ c`) and independent relocated PCs — closing the
3rd `CoreToFullSsa.directCall` projection branch (Carbon #444 P2-B). -/
theorem Site.retained_of_soleUse_tailCallDirectImport {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    {related : State World → State World → Prop} {s t : State World}
    {beforeEntry afterEntry : List ssa.ValId}
    {b : Nat} {blk : ssa.SsaBlock} {callee : ssa.FuncId} {args : Specret.Values}
    {tm' : ssa.SsaTerm} {us : Specret.Values} {modAtom funAtom : Nat} {exempt : ssa.ValId → Prop}
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (hblk : before.blocks.val[b]? = some blk)
    (hterm : blk.term = .TailCallDirect callee args)
    (huses : opt.ir.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok us)
    (hsubst : opt.ir.term_subst_uses blk.term edit.rest = ok tm')
    (hsrcCode : CoreToFullSsa.codeAt source s =
      some (.control (.callImport modAtom funAtom (args.val.map (CoreToFullSsa.operand beforeEntry)) .tail)))
    (htgtCode : ∀ s1 : Slice ssa.ValId, tm' = .TailCallDirect callee { slice := s1 } →
      CoreToFullSsa.codeAt target t =
        some (.control (.callImport modAtom funAtom (s1.val.map (CoreToFullSsa.operand afterEntry)) .tail)))
    (hvals : ValuesExcept edit.rest exempt beforeEntry afterEntry s.frame.regs t.frame.regs)
    (hexempt : ∀ u ∈ us.val, u ≠ edit.parameter → ¬ exempt u)
    (hcallRel : ∀ vals : List FullVal,
      step runtime source s = callExt runtime source.exports source.funs s modAtom funAtom vals .tail →
      StrictMatchStep (step runtime source) related s (callExt runtime target.exports target.funs t modAtom funAtom vals .tail)) :
    StrictMatchStep (step runtime source) related s (step runtime target t) := by
  have hnotMem : edit.parameter ∉ us.val := (hsole b blk hblk).1 us huses
  have hnotEx : ∀ u ∈ us.val, ¬ exempt u := fun u hu => hexempt u hu (fun heq => hnotMem (heq ▸ hu))
  rw [hterm] at huses hsubst
  have happ := FactOperands.append_uses huses
  rw [vec_new_val_nil, List.nil_append, BeamcProofs.Ssa.deref_val] at happ
  rw [happ] at hnotEx
  simp only [opt.ir.term_subst_uses, alloc.vec.Vec.deref_mut, lift, bind_ok] at hsubst
  obtain ⟨s1, hs1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
  have htm' : tm' = .TailCallDirect callee { slice := s1 } := (Result.ok_injective hsubst).symm
  have hargsEq := hvals.read_operands hnotEx hs1
  have hsrc : step runtime source s = execTerm runtime source s
      (.callImport modAtom funAtom (args.val.map (CoreToFullSsa.operand beforeEntry)) .tail) := by
    change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some x => exec runtime source s x) = _
    rw [hsrcCode]; rfl
  have htgt : step runtime target t = execTerm runtime target t
      (.callImport modAtom funAtom (s1.val.map (CoreToFullSsa.operand afterEntry)) .tail) := by
    change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some x => exec runtime target t x) = _
    rw [htgtCode s1 htm']; rfl
  rw [htgt]; simp only [execTerm]
  cases hreadT : (s1.val.map (CoreToFullSsa.operand afterEntry)).mapM (Operand.read t.frame.regs) with
  | none => trivial
  | some vals =>
    have hreadS : (args.val.map (CoreToFullSsa.operand beforeEntry)).mapM (Operand.read s.frame.regs) = some vals :=
      hargsEq.trans hreadT
    exact hcallRel vals (by rw [hsrc]; simp only [execTerm, hreadS])

/-- Compatibility of `CoreToFullSsa.term` projections for `.TailCallDirect` across all 3
`CoreToFullSsa.directCall` branches (`.callDirect`, `.callWorker`, cross-module `.callImport`). -/
def DirectCallCompat (beforeEntry afterEntry : List ssa.ValId)
    (argsS argsT : List ssa.ValId) (ftS ftT : Term) : Prop :=
  (∃ pcS pcT,
    ftS = .callDirect pcS (argsS.map (CoreToFullSsa.operand beforeEntry)) .tail ∧
    ftT = .callDirect pcT (argsT.map (CoreToFullSsa.operand afterEntry)) .tail) ∨
  (∃ pcS pcT params,
    ftS = .callWorker pcS params (argsS.map (CoreToFullSsa.operand beforeEntry)) .tail ∧
    ftT = .callWorker pcT params (argsT.map (CoreToFullSsa.operand afterEntry)) .tail) ∨
  (∃ modAtom funAtom,
    ftS = .callImport modAtom funAtom (argsS.map (CoreToFullSsa.operand beforeEntry)) .tail ∧
    ftT = .callImport modAtom funAtom (argsT.map (CoreToFullSsa.operand afterEntry)) .tail)

/-- An actual outgoing block-argument edge of a terminator `tm`. -/
inductive TermJumpEdge : ssa.SsaTerm → ssa.BlockId → List ssa.ValId → Prop where
  | jump {dst : ssa.BlockId} {args : Specret.Values} :
      TermJumpEdge (.Jump dst args) dst args.val
  | branchYes {cond : ssa.ValId} {yes : ssa.BlockId} {ys : Specret.Values}
      {no : ssa.BlockId} {ns : Specret.Values} :
      TermJumpEdge (.Branch cond yes ys no ns) yes ys.val
  | branchNo {cond : ssa.ValId} {yes : ssa.BlockId} {ys : Specret.Values}
      {no : ssa.BlockId} {ns : Specret.Values} :
      TermJumpEdge (.Branch cond yes ys no ns) no ns.val

/-- Bundled post-step continuation obligations for a retained terminator step. -/
structure TermContinuations (runtime : Runtime World) (source target : Program)
    (before after : ssa.SsaFunction) (baseBefore baseAfter : Nat)
    (beforeEntry afterEntry : List ssa.ValId) (tm : ssa.SsaTerm) (ftS ftT : Term)
    (related : State World → State World → Prop) (s t : State World) : Prop where
  onReturn : ∀ vals : List FullVal,
    step runtime source s = returnValues s vals →
    StrictMatchStep (step runtime source) related s (returnValues t vals)
  onReturnOne : ∀ v : FullVal,
    step runtime source s = returnValue s v →
    StrictMatchStep (step runtime source) related s (returnValue t v)
  onJump : ∀ (dst : ssa.BlockId) (args : List ssa.ValId) (dstBlkS : ssa.SsaBlock) (vals : List FullVal),
    TermJumpEdge tm dst args →
    before.blocks.val[dst.val]? = some dstBlkS →
    vals.length = dstBlkS.params.val.length →
    (args.map (CoreToFullSsa.operand beforeEntry)).mapM (Operand.read s.frame.regs) = some vals →
    related
      (startFailureState runtime
        (s.withRegs (((dstBlkS.params.val.map (CoreToFullSsa.slot beforeEntry)).zip vals).foldl
          (fun regs (slot, v) => regs.write slot v) s.frame.regs))
        (CoreToFullSsa.blockPc before baseBefore dst.val))
      (startFailureState runtime
        (t.withRegs (((dstBlkS.params.val.map (CoreToFullSsa.slot afterEntry)).zip vals).foldl
          (fun regs (slot, v) => regs.write slot v) t.frame.regs))
        (CoreToFullSsa.blockPc after baseAfter dst.val))
  onCallLocal : ∀ (pcS pcT : Nat) (vals : List FullVal),
    ((∃ argsS argsT, ftS = .callDirect pcS argsS .tail ∧ ftT = .callDirect pcT argsT .tail) ∨
     (∃ params argsS argsT, ftS = .callWorker pcS params argsS .tail ∧ ftT = .callWorker pcT params argsT .tail)) →
    step runtime source s = callLocal runtime s pcS vals .tail →
    StrictMatchStep (step runtime source) related s (callLocal runtime t pcT vals .tail)
  onCallExt : ∀ (modAtom funAtom : Nat) (vals : List FullVal),
    step runtime source s = callExt runtime source.exports source.funs s modAtom funAtom vals .tail →
    StrictMatchStep (step runtime source) related s (callExt runtime target.exports target.funs t modAtom funAtom vals .tail)
  onCallFun : ∀ (fv : FullVal) (vals : List FullVal),
    step runtime source s = callFun runtime source.exports source.funs s fv vals .tail →
    StrictMatchStep (step runtime source) related s (callFun runtime target.exports target.funs t fv vals .tail)
  onCallApply : ∀ (mv fv : FullVal) (vals : List FullVal),
    step runtime source s = apply runtime source.exports source.funs s mv fv vals .tail →
    StrictMatchStep (step runtime source) related s (apply runtime target.exports target.funs t mv fv vals .tail)

/-- **Unified Constructive `Site.retained_of_soleUse_term` Dispatcher (100% of `CoreToFullSsa.term`):**
Dispatches EVERY `ssa.SsaTerm` constructor accepted by `CoreToFullSsa.term` — `Return`, `Jump`,
`Branch`, all 3 `TailCallDirect` branches (`.callDirect`, `.callWorker`, cross-module `.callImport`),
`TailCallBif`, `TailCallFun`, `TailCallApply`, and `Unreachable` — under real `apply_subst` (`m ↦ c`)
and independent relocated PCs. -/
theorem Site.retained_of_soleUse_term {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    {related : State World → State World → Prop} {s t : State World}
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {localBefore localAfter : ssa.FuncId → Option Nat}
    {linkBefore linkAfter : CoreToFullSsa.Link}
    {b : Nat} {blk : ssa.SsaBlock}
    {tm' : ssa.SsaTerm} {us : Specret.Values} {ftS ftT : Term} {exempt : ssa.ValId → Prop}
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (hblk : before.blocks.val[b]? = some blk)
    (huses : opt.ir.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok us)
    (hsubst : opt.ir.term_subst_uses blk.term edit.rest = ok tm')
    (hprojS : CoreToFullSsa.term before baseBefore beforeEntry localBefore blk.term linkBefore = some ftS)
    (hprojT : CoreToFullSsa.term after baseAfter afterEntry localAfter tm' linkAfter = some ftT)
    (hsrcCode : CoreToFullSsa.codeAt source s = some (.control ftS))
    (htgtCode : CoreToFullSsa.codeAt target t = some (.control ftT))
    (hvals : ValuesExcept edit.rest exempt beforeEntry afterEntry s.frame.regs t.frame.regs)
    (hexempt : ∀ u ∈ us.val, u ≠ edit.parameter → ¬ exempt u)
    (hparam0 : (Operand.param 0).read s.frame.regs = (Operand.param 0).read t.frame.regs)
    (hblkParams : ∀ (dst : ssa.BlockId) (blkS : ssa.SsaBlock),
      before.blocks.val[dst.val]? = some blkS →
      ∃ blkT, after.blocks.val[dst.val]? = some blkT ∧ blkT.params = blkS.params)
    (hdirect : ∀ callee args s1,
      blk.term = .TailCallDirect callee args →
      tm' = .TailCallDirect callee { slice := s1 } →
      DirectCallCompat beforeEntry afterEntry args.val s1.val ftS ftT)
    (hcont : TermContinuations runtime source target before after baseBefore baseAfter
      beforeEntry afterEntry blk.term ftS ftT related s t) :
    StrictMatchStep (step runtime source) related s (step runtime target t) := by
  cases htm : blk.term with
  | Return retIds =>
    exact Site.retained_of_soleUse_return hsole hblk htm huses hsubst hprojS hprojT
      hsrcCode htgtCode hvals hexempt hcont.onReturn
  | Jump dst args =>
    have hprojS' := hprojS
    rw [htm] at hprojS'
    simp only [CoreToFullSsa.term, CoreToFullSsa.edge] at hprojS'
    cases hdstS : before.blocks.val[dst.val]? with
    | none => simp [hdstS, Option.bind_eq_bind] at hprojS'
    | some dstBlkS =>
      obtain ⟨dstBlkT, hdstT, hparamsEq⟩ := hblkParams dst dstBlkS hdstS
      exact Site.retained_of_soleUse_jump hsole hblk htm huses hsubst hprojS hprojT
        hsrcCode htgtCode hdstS hdstT hparamsEq hvals hexempt
        (fun vals hlen hreadS => hcont.onJump dst args.val dstBlkS vals (htm ▸ TermJumpEdge.jump) hdstS hlen hreadS)
  | Branch cond yes ys no ns =>
    have hprojS' := hprojS
    rw [htm] at hprojS'
    simp only [CoreToFullSsa.term, CoreToFullSsa.edge] at hprojS'
    cases hyesS : before.blocks.val[yes.val]? with
    | none => simp [hyesS, Option.bind_eq_bind] at hprojS'
    | some yesBlkS =>
      cases hnoS : before.blocks.val[no.val]? with
      | none => simp [hyesS, hnoS, Option.bind_eq_bind] at hprojS'
      | some noBlkS =>
        obtain ⟨yesBlkT, hyesT, hyesParamsEq⟩ := hblkParams yes yesBlkS hyesS
        obtain ⟨noBlkT, hnoT, hnoParamsEq⟩ := hblkParams no noBlkS hnoS
        exact Site.retained_of_soleUse_branch hsole hblk htm huses hsubst hprojS hprojT
          hsrcCode htgtCode hyesS hyesT hyesParamsEq hnoS hnoT hnoParamsEq hvals hexempt
          (fun vals hlen hreadS => hcont.onJump yes ys.val yesBlkS vals (htm ▸ TermJumpEdge.branchYes) hyesS hlen hreadS)
          (fun vals hlen hreadS => hcont.onJump no ns.val noBlkS vals (htm ▸ TermJumpEdge.branchNo) hnoS hlen hreadS)
  | TailCallDirect callee args =>
    have hsubst' := hsubst
    rw [htm] at hsubst'
    simp only [opt.ir.term_subst_uses, alloc.vec.Vec.deref_mut, lift, bind_ok] at hsubst'
    obtain ⟨s1, _, hsubst'⟩ := (bind_eq_ok _ _ _).mp hsubst'
    have htm' : tm' = .TailCallDirect callee { slice := s1 } := (Result.ok_injective hsubst').symm
    rcases hdirect callee args s1 htm htm' with
        ⟨pcS, pcT, hftS, hftT⟩ | ⟨pcS, pcT, params, hftS, hftT⟩ | ⟨modAtom, funAtom, hftS, hftT⟩
    · rw [hftS] at hsrcCode; rw [hftT] at htgtCode
      exact Site.retained_of_soleUse_tailCallDirect hsole hblk htm huses hsubst hsrcCode
        (fun s1' heq => by
          have : s1' = s1 := by
            have := ssa.SsaTerm.TailCallDirect.inj (heq.symm.trans htm')
            exact congrArg (·.slice) this.2
          subst this; exact htgtCode)
        hvals hexempt (fun vals hstep => hcont.onCallLocal pcS pcT vals (Or.inl ⟨_, _, hftS, hftT⟩) hstep)
    · rw [hftS] at hsrcCode; rw [hftT] at htgtCode
      exact Site.retained_of_soleUse_tailCallWorker hsole hblk htm huses hsubst hsrcCode
        (fun s1' heq => by
          have : s1' = s1 := by
            have := ssa.SsaTerm.TailCallDirect.inj (heq.symm.trans htm')
            exact congrArg (·.slice) this.2
          subst this; exact htgtCode)
        hvals hexempt (fun vals _ hstep => hcont.onCallLocal pcS pcT vals (Or.inr ⟨params, _, _, hftS, hftT⟩) hstep)
    · rw [hftS] at hsrcCode; rw [hftT] at htgtCode
      exact Site.retained_of_soleUse_tailCallDirectImport hsole hblk htm huses hsubst hsrcCode
        (fun s1' heq => by
          have : s1' = s1 := by
            have := ssa.SsaTerm.TailCallDirect.inj (heq.symm.trans htm')
            exact congrArg (·.slice) this.2
          subst this; exact htgtCode)
        hvals hexempt (hcont.onCallExt modAtom funAtom)
  | TailCallBif modAtom funAtom args =>
    exact Site.retained_of_soleUse_tailCallBif hsole hblk htm huses hsubst hprojS hprojT
      hsrcCode htgtCode hvals hexempt (hcont.onCallExt modAtom.val funAtom.val)
  | TailCallFun funVal args =>
    exact Site.retained_of_soleUse_tailCallFun hsole hblk htm huses hsubst hprojS hprojT
      hsrcCode htgtCode hvals hexempt hcont.onCallFun
  | TailCallApply modVal funVal args =>
    exact Site.retained_of_soleUse_tailCallApply hsole hblk htm huses hsubst hprojS hprojT
      hsrcCode htgtCode hvals hexempt hcont.onCallApply
  | Unreachable =>
    exact Site.retained_of_soleUse_unreachable htm hsubst hprojS hprojT
      hsrcCode htgtCode hparam0 hcont.onReturnOne
  | _ =>
    rw [htm] at hprojS
    simp only [CoreToFullSsa.term] at hprojS
    cases hprojS

/-! ### Plain Predecessor Rewritten Edge (`hoistedJump`) & Non-Tail `.control` Instructions (`retainedControlInstr`) -/

private theorem read_operands_set_at {table : Slice ssa.ValId} {exempt : ssa.ValId → Prop}
    {beforeEntry afterEntry : List ssa.ValId} {rS rT : RegFile}
    (hvals : ValuesExcept table exempt beforeEntry afterEntry rS rT)
    {args : List ssa.ValId} {argsRewritten : Slice ssa.ValId} {argsAfter : Slice ssa.ValId}
    {pidx : Nat} {origArg : ssa.ValId} {origVal : FullVal} {valsT : List FullVal}
    (hnot : ∀ u ∈ args, ¬ exempt u)
    (hlen : argsRewritten.val.length = args.length)
    (hother : ∀ j, j ≠ pidx → argsRewritten.val[j]? = args[j]?)
    (hpidxLt : pidx < args.length)
    (horigAt : args[pidx]? = some origArg)
    (horigRead : (CoreToFullSsa.operand beforeEntry origArg).read rS = some origVal)
    (hsubst : opt.ir.r_all argsRewritten table = ok argsAfter)
    (hreadT : (argsAfter.val.map (CoreToFullSsa.operand afterEntry)).mapM (Operand.read rT) = some valsT) :
    (args.map (CoreToFullSsa.operand beforeEntry)).mapM (Operand.read rS) = some (valsT.set pidx origVal) := by
  have hrew := RewriteSubst.operand_rows hsubst
  rw [hrew] at hreadT
  have hlenT : valsT.length = args.length := by
    have hm := mapM_read_length rT _ valsT hreadT
    rw [List.length_map, List.length_map, hlen] at hm
    exact hm
  have haux : ∀ (xs bs : List ssa.ValId) (vs : List FullVal) (k : Nat),
      (∀ u ∈ xs, ¬ exempt u) →
      bs.length = xs.length →
      vs.length = xs.length →
      (∀ j, j ≠ k → bs[j]? = xs[j]?) →
      k < xs.length →
      xs[k]? = some origArg →
      ((bs.map fun id => table.val[id.val]?.getD id).map (CoreToFullSsa.operand afterEntry)).mapM
        (Operand.read rT) = some vs →
      (xs.map (CoreToFullSsa.operand beforeEntry)).mapM (Operand.read rS) = some (vs.set k origVal) := by
    intro xs
    induction xs with
    | nil => intro _ _ _ _ _ _ _ hk; cases hk
    | cons a xs ih =>
      intro bs vs k hn hbl hvl hoth hk hat hrt
      cases bs with
      | nil => cases hbl
      | cons b bs =>
        cases vs with
        | nil => cases hvl
        | cons v vs =>
          simp only [List.map_cons, List.mapM_cons] at hrt ⊢
          cases hhead : (CoreToFullSsa.operand afterEntry (table.val[b.val]?.getD b)).read rT with
          | none => rw [hhead] at hrt; cases hrt
          | some vh =>
            rw [hhead] at hrt
            cases htail : ((bs.map fun id => table.val[id.val]?.getD id).map
                (CoreToFullSsa.operand afterEntry)).mapM (Operand.read rT) with
            | none => rw [htail] at hrt; cases hrt
            | some vt =>
              rw [htail] at hrt
              obtain ⟨hvEq, hvsEq⟩ := List.cons.inj (Option.some.inj hrt)
              subst hvEq; subst hvsEq
              have hnotTail : ∀ u ∈ xs, ¬ exempt u := fun u hm => hn u (List.mem_cons_of_mem _ hm)
              cases k with
              | zero =>
                have haEq : a = origArg := Option.some.inj hat
                subst haEq
                simp only [horigRead, List.set_cons_zero]
                have htailEq : (xs.map (CoreToFullSsa.operand beforeEntry)).mapM (Operand.read rS) = some vt := by
                  have hsame : bs = xs := by
                    apply List.ext_getElem (Nat.succ.inj hbl)
                    intro j hj1 hj2
                    have h := hoth (j + 1) (Nat.succ_ne_zero j)
                    simpa [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2] using h
                  rw [hsame] at htail
                  have heq : ∀ (l : List ssa.ValId), (∀ u ∈ l, ¬ exempt u) →
                      (l.map (CoreToFullSsa.operand beforeEntry)).mapM (Operand.read rS) =
                      ((l.map fun id => table.val[id.val]?.getD id).map (CoreToFullSsa.operand afterEntry)).mapM
                        (Operand.read rT) := by
                    intro l
                    induction l with
                    | nil => intro _; rfl
                    | cons x ys ihx =>
                      intro hnx
                      have hxne : ¬ exempt x := hnx x (List.mem_cons_self ..)
                      have hnxs : ∀ u ∈ ys, ¬ exempt u := fun u hm => hnx u (List.mem_cons_of_mem _ hm)
                      simp only [List.map_cons, List.mapM_cons, hvals x hxne, ihx hnxs]
                  rw [heq xs hnotTail, htail]
                rw [htailEq]; rfl
              | succ k' =>
                have hba : b = a := by
                  have h := hoth 0 (Nat.zero_ne_add_one k')
                  exact Option.some.inj h
                rw [hba] at hhead
                have hane : ¬ exempt a := hn a (List.mem_cons_self ..)
                have haRead : (CoreToFullSsa.operand beforeEntry a).read rS = some vh :=
                  (hvals a hane).trans hhead
                have hrest := ih bs vt k' hnotTail (Nat.succ.inj hbl) (Nat.succ.inj hvl)
                  (fun j hj => hoth (j + 1) (by omega)) (Nat.lt_of_succ_lt_succ hk)
                  (by simpa using hat) htail
                simp only [haRead, hrest, List.set_cons_succ]; rfl
  exact haux args argsRewritten.val valsT pidx hnot hlen hlenT hother hpidxLt horigAt hreadT

/-- **Constructive `Site` discharge for a plain predecessor's rewritten `Jump h` edge**
(`crates/beamc-core/src/opt/bsm.rs:384-386`, Carbon #447 P2-1):
On a plain predecessor `pred` (`!is_ctx[a]`), `hoist_one` replaces `args[edit.position]` with the
fresh `BsStartMatch` result `nm` before running `apply_subst` (`edit.rest`).
- Every other argument `j ≠ edit.position` is untouched by the edge rewrite and does not read
  `edit.parameter` (by `SoleUseAtStart`), so `ValuesExceptParam` proves identical reads in source
  and target;
- At `j = edit.position`, source passes the original bitstring `origVal` while target passes the
  hoisted match-context cursor `valsT[edit.position]`. -/
theorem Site.hoistedJump_of_soleUse {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    {related : State World → State World → Prop} {s t : State World}
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {localBefore localAfter : ssa.FuncId → Option Nat}
    {linkBefore linkAfter : CoreToFullSsa.Link}
    {pred : Nat} {blk : ssa.SsaBlock} {args argsRewritten : Specret.Values}
    {origArg : ssa.ValId} {origVal : FullVal}
    {tm' : ssa.SsaTerm} {us : Specret.Values} {ftS ftT : Term}
    {hdrBlkS hdrBlkT : ssa.SsaBlock} {exempt : ssa.ValId → Prop}
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (hblk : before.blocks.val[pred]? = some blk)
    (hterm : blk.term = .Jump (UScalar.cast .U32 h) args)
    (huses : opt.ir.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok us)
    (hlenRew : argsRewritten.val.length = args.val.length)
    (hotherRew : ∀ j, j ≠ edit.position.val → argsRewritten.val[j]? = args.val[j]?)
    (hpidxLt : edit.position.val < args.val.length)
    (horigAt : args.val[edit.position.val]? = some origArg)
    (horigRead : (CoreToFullSsa.operand beforeEntry origArg).read s.frame.regs = some origVal)
    (hsubst : opt.ir.term_subst_uses (.Jump (UScalar.cast .U32 h) argsRewritten) edit.rest = ok tm')
    (hprojS : CoreToFullSsa.term before baseBefore beforeEntry localBefore blk.term linkBefore = some ftS)
    (hprojT : CoreToFullSsa.term after baseAfter afterEntry localAfter tm' linkAfter = some ftT)
    (hsrcCode : CoreToFullSsa.codeAt source s = some (.control ftS))
    (htgtCode : CoreToFullSsa.codeAt target t = some (.control ftT))
    (hhdrS : before.blocks.val[(UScalar.cast .U32 h : ssa.BlockId).val]? = some hdrBlkS)
    (hhdrT : after.blocks.val[(UScalar.cast .U32 h : ssa.BlockId).val]? = some hdrBlkT)
    (hparamsEq : hdrBlkT.params = hdrBlkS.params)
    (hvals : ValuesExcept edit.rest exempt beforeEntry afterEntry s.frame.regs t.frame.regs)
    (hexempt : ∀ u ∈ us.val, u ≠ edit.parameter → ¬ exempt u)
    (hjumpRel : ∀ valsT : List FullVal, valsT.length = hdrBlkS.params.val.length →
      ((argsRewritten.val.map fun id => edit.rest.val[id.val]?.getD id).map
        (CoreToFullSsa.operand afterEntry)).mapM (Operand.read t.frame.regs) = some valsT →
      related
        (startFailureState runtime
          (s.withRegs (((hdrBlkS.params.val.map (CoreToFullSsa.slot beforeEntry)).zip
            (valsT.set edit.position.val origVal)).foldl
            (fun regs (slot, v) => regs.write slot v) s.frame.regs))
          (CoreToFullSsa.blockPc before baseBefore (UScalar.cast .U32 h : ssa.BlockId).val))
        (startFailureState runtime
          (t.withRegs (((hdrBlkS.params.val.map (CoreToFullSsa.slot afterEntry)).zip valsT).foldl
            (fun regs (slot, v) => regs.write slot v) t.frame.regs))
          (CoreToFullSsa.blockPc after baseAfter (UScalar.cast .U32 h : ssa.BlockId).val))) :
    StrictMatchStep (step runtime source) related s (step runtime target t) := by
  have hnotMem : edit.parameter ∉ us.val := (hsole pred blk hblk).1 us huses
  have hnotEx : ∀ u ∈ us.val, ¬ exempt u := fun u hu => hexempt u hu (fun heq => hnotMem (heq ▸ hu))
  rw [hterm] at huses hprojS
  have happ := FactOperands.append_uses huses
  rw [vec_new_val_nil, List.nil_append, BeamcProofs.Ssa.deref_val] at happ
  rw [happ] at hnotEx
  simp only [opt.ir.term_subst_uses, alloc.vec.Vec.deref_mut, lift, bind_ok] at hsubst
  obtain ⟨s1, hs1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
  cases Result.ok_injective hsubst
  simp only [CoreToFullSsa.term, CoreToFullSsa.edge, hhdrS, hhdrT] at hprojS hprojT
  have hlenEq : s1.val.length = args.val.length := by
    rw [RewriteSubst.operand_rows hs1, List.length_map]; exact hlenRew
  have hlenEqV : (({ slice := s1 } : alloc.vec.Vec ssa.ValId).val).length = args.val.length := hlenEq
  by_cases hlen : hdrBlkS.params.val.length = args.val.length
  · have hlenT : hdrBlkS.params.val.length = s1.val.length := hlen.trans hlenEq.symm
    simp [hlen, hlenEqV, hparamsEq] at hprojS hprojT
    subst ftS; subst ftT
    have hsrc : step runtime source s = execTerm runtime source s
        (.condBr (.constant (.bool true))
          ⟨CoreToFullSsa.blockPc before baseBefore (UScalar.cast .U32 h : ssa.BlockId).val,
            (hdrBlkS.params.val.zip args.val).map (fun (d, a) => (CoreToFullSsa.slot beforeEntry d, CoreToFullSsa.operand beforeEntry a))⟩
          ⟨CoreToFullSsa.blockPc before baseBefore (UScalar.cast .U32 h : ssa.BlockId).val,
            (hdrBlkS.params.val.zip args.val).map (fun (d, a) => (CoreToFullSsa.slot beforeEntry d, CoreToFullSsa.operand beforeEntry a))⟩) := by
      change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some x => exec runtime source s x) = _
      rw [hsrcCode]; simp [exec]
    have htgt : step runtime target t = execTerm runtime target t
        (.condBr (.constant (.bool true))
          ⟨CoreToFullSsa.blockPc after baseAfter (UScalar.cast .U32 h : ssa.BlockId).val,
            (hdrBlkS.params.val.zip s1.val).map (fun (d, a) => (CoreToFullSsa.slot afterEntry d, CoreToFullSsa.operand afterEntry a))⟩
          ⟨CoreToFullSsa.blockPc after baseAfter (UScalar.cast .U32 h : ssa.BlockId).val,
            (hdrBlkS.params.val.zip s1.val).map (fun (d, a) => (CoreToFullSsa.slot afterEntry d, CoreToFullSsa.operand afterEntry a))⟩) := by
      change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some x => exec runtime target t x) = _
      rw [htgtCode]; simp [exec]; rfl
    rw [htgt]
    change StrictMatchStep (step runtime source) related s (execEdge runtime t
      ⟨CoreToFullSsa.blockPc after baseAfter (UScalar.cast .U32 h : ssa.BlockId).val,
        (hdrBlkS.params.val.zip s1.val).map (fun (d, a) => (CoreToFullSsa.slot afterEntry d, CoreToFullSsa.operand afterEntry a))⟩)
    unfold execEdge
    rw [edge_zipMapM afterEntry t.frame.regs hdrBlkS.params.val s1.val hlenT]
    cases hreadT : (s1.val.map (CoreToFullSsa.operand afterEntry)).mapM (Operand.read t.frame.regs) with
    | none => trivial
    | some valsT =>
      have hreadS := read_operands_set_at hvals hnotEx hlenRew hotherRew hpidxLt horigAt horigRead hs1 hreadT
      have hvalsLen : valsT.length = hdrBlkS.params.val.length := by
        have hm := mapM_read_length t.frame.regs _ valsT hreadT
        rw [List.length_map] at hm; omega
      simp only [Option.map_some]
      obtain ⟨trS, hjS, hevS⟩ := jump_step_eq runtime
        (s.withRegs (((hdrBlkS.params.val.map (CoreToFullSsa.slot beforeEntry)).zip
          (valsT.set edit.position.val origVal)).foldl
          (fun regs (slot, v) => regs.write slot v) s.frame.regs))
        (CoreToFullSsa.blockPc before baseBefore (UScalar.cast .U32 h : ssa.BlockId).val)
      obtain ⟨trT, hjT, hevT⟩ := jump_step_eq runtime
        (t.withRegs (((hdrBlkS.params.val.map (CoreToFullSsa.slot afterEntry)).zip valsT).foldl
          (fun regs (slot, v) => regs.write slot v) t.frame.regs))
        (CoreToFullSsa.blockPc after baseAfter (UScalar.cast .U32 h : ssa.BlockId).val)
      have hstepS : step runtime source s =
          .next trS (startFailureState runtime
            (s.withRegs (((hdrBlkS.params.val.map (CoreToFullSsa.slot beforeEntry)).zip
              (valsT.set edit.position.val origVal)).foldl
              (fun regs (slot, v) => regs.write slot v) s.frame.regs))
            (CoreToFullSsa.blockPc before baseBefore (UScalar.cast .U32 h : ssa.BlockId).val)) := by
        rw [hsrc]
        change execEdge runtime s
          ⟨CoreToFullSsa.blockPc before baseBefore (UScalar.cast .U32 h : ssa.BlockId).val,
            (hdrBlkS.params.val.zip args.val).map (fun (d, a) => (CoreToFullSsa.slot beforeEntry d, CoreToFullSsa.operand beforeEntry a))⟩ = _
        unfold execEdge
        rw [edge_zipMapM beforeEntry s.frame.regs hdrBlkS.params.val args.val hlen, hreadS]
        exact hjS
      rw [hjT]
      exact StrictMatchStep.of_one_step hstepS (by simp [hevS, hevT])
        (hjumpRel valsT hvalsLen (RewriteSubst.operand_rows hs1 ▸ hreadT))
  · simp [hlen, Option.bind_eq_bind] at hprojS

/-- Compatibility of `CoreToFullSsa.instr` projections for non-tail `.CallDirect` across all 3
`CoreToFullSsa.directCall` branches (`.callDirect`, `.callWorker`, cross-module `.callImport`)
with `.keepMany` return destination slots. -/
def DirectCallKeepManyCompat (beforeEntry afterEntry : List ssa.ValId)
    (dsts : List ssa.ValId) (argsS argsT : List ssa.ValId) (ctS ctT : Term) : Prop :=
  (∃ pcS pcT,
    ctS = .callDirect pcS (argsS.map (CoreToFullSsa.operand beforeEntry))
      (.keepMany (dsts.map (CoreToFullSsa.slot beforeEntry))) ∧
    ctT = .callDirect pcT (argsT.map (CoreToFullSsa.operand afterEntry))
      (.keepMany (dsts.map (CoreToFullSsa.slot afterEntry)))) ∨
  (∃ pcS pcT params,
    ctS = .callWorker pcS params (argsS.map (CoreToFullSsa.operand beforeEntry))
      (.keepMany (dsts.map (CoreToFullSsa.slot beforeEntry))) ∧
    ctT = .callWorker pcT params (argsT.map (CoreToFullSsa.operand afterEntry))
      (.keepMany (dsts.map (CoreToFullSsa.slot afterEntry)))) ∨
  (∃ modAtom funAtom,
    ctS = .callImport modAtom funAtom (argsS.map (CoreToFullSsa.operand beforeEntry))
      (.keepMany (dsts.map (CoreToFullSsa.slot beforeEntry))) ∧
    ctT = .callImport modAtom funAtom (argsT.map (CoreToFullSsa.operand afterEntry))
      (.keepMany (dsts.map (CoreToFullSsa.slot afterEntry))))

/-- The actual SSA destination list defined by a retained non-tail `.control` instruction `ins`. -/
inductive InstrDests : ssa.SsaInstr → List ssa.ValId → Prop where
  | primBif {dsts args : Specret.Values} {idx : ssa.InlineBif} {modAtom funAtom : U32} {dst : ssa.ValId} :
      dsts.val = [dst] → InstrDests (.Prim dsts (.Bif idx modAtom funAtom) args none) [dst]
  | callDirect {dsts args : Specret.Values} {callee : ssa.FuncId} :
      InstrDests (.CallDirect dsts callee args none) dsts.val
  | callBif {dst : ssa.ValId} {modAtom funAtom : U32} {args : Specret.Values} :
      InstrDests (.CallBif dst modAtom funAtom args none) [dst]
  | callApply {dst modVal funVal : ssa.ValId} {args : Specret.Values} :
      InstrDests (.CallApply dst modVal funVal args none) [dst]
  | callFun {dst funVal : ssa.ValId} {args : Specret.Values} :
      InstrDests (.CallFun dst funVal args none) [dst]

/-- Bundled post-step continuation obligations for a retained non-tail `.control` instruction
(`CallDirect`, `CallBif`, `CallApply`, `CallFun`, `.Prim (.Bif ..)`, `RedsCheck`).
Pins every `pcS`/`pcT` to the projected `ctS`/`ctT`, every `dst`/`dsts` to `InstrDests ins`,
and every `cost` to `ins = .RedsCheck c`, leaving zero unconstrained variables! -/
structure ControlInstrContinuations (runtime : Runtime World) (source target : Program)
    (beforeEntry afterEntry : List ssa.ValId) (ins : ssa.SsaInstr) (ctS ctT : Term)
    (related : State World → State World → Prop) (s t : State World) : Prop where
  onCallLocalKeepMany : ∀ (pcS pcT : Nat) (dsts : List ssa.ValId) (vals : List FullVal),
    InstrDests ins dsts →
    ((∃ argsS argsT,
        ctS = .callDirect pcS argsS (.keepMany (dsts.map (CoreToFullSsa.slot beforeEntry))) ∧
        ctT = .callDirect pcT argsT (.keepMany (dsts.map (CoreToFullSsa.slot afterEntry)))) ∨
     (∃ params argsS argsT,
        ctS = .callWorker pcS params argsS (.keepMany (dsts.map (CoreToFullSsa.slot beforeEntry))) ∧
        ctT = .callWorker pcT params argsT (.keepMany (dsts.map (CoreToFullSsa.slot afterEntry))))) →
    step runtime source s = callLocal runtime s pcS vals (.keepMany (dsts.map (CoreToFullSsa.slot beforeEntry))) →
    step runtime target t = callLocal runtime t pcT vals (.keepMany (dsts.map (CoreToFullSsa.slot afterEntry))) →
    StrictMatchStep (step runtime source) related s
      (callLocal runtime t pcT vals (.keepMany (dsts.map (CoreToFullSsa.slot afterEntry))))
  onCallExtKeepMany : ∀ (modAtom funAtom : Nat) (dsts : List ssa.ValId) (vals : List FullVal),
    InstrDests ins dsts →
    step runtime source s = callExt runtime source.exports source.funs s modAtom funAtom vals
      (.keepMany (dsts.map (CoreToFullSsa.slot beforeEntry))) →
    step runtime target t = callExt runtime target.exports target.funs t modAtom funAtom vals
      (.keepMany (dsts.map (CoreToFullSsa.slot afterEntry))) →
    StrictMatchStep (step runtime source) related s
      (callExt runtime target.exports target.funs t modAtom funAtom vals (.keepMany (dsts.map (CoreToFullSsa.slot afterEntry))))
  onCallExtKeep : ∀ (modAtom funAtom : Nat) (dst : ssa.ValId) (vals : List FullVal),
    InstrDests ins [dst] →
    step runtime source s = callExt runtime source.exports source.funs s modAtom funAtom vals (.keep (CoreToFullSsa.slot beforeEntry dst)) →
    step runtime target t = callExt runtime target.exports target.funs t modAtom funAtom vals (.keep (CoreToFullSsa.slot afterEntry dst)) →
    StrictMatchStep (step runtime source) related s
      (callExt runtime target.exports target.funs t modAtom funAtom vals (.keep (CoreToFullSsa.slot afterEntry dst)))
  onCallFunKeep : ∀ (dst : ssa.ValId) (fv : FullVal) (vals : List FullVal),
    InstrDests ins [dst] →
    step runtime source s = callFun runtime source.exports source.funs s fv vals (.keep (CoreToFullSsa.slot beforeEntry dst)) →
    step runtime target t = callFun runtime target.exports target.funs t fv vals (.keep (CoreToFullSsa.slot afterEntry dst)) →
    StrictMatchStep (step runtime source) related s
      (callFun runtime target.exports target.funs t fv vals (.keep (CoreToFullSsa.slot afterEntry dst)))
  onCallApplyKeep : ∀ (dst : ssa.ValId) (mv fv : FullVal) (vals : List FullVal),
    InstrDests ins [dst] →
    step runtime source s = apply runtime source.exports source.funs s mv fv vals (.keep (CoreToFullSsa.slot beforeEntry dst)) →
    step runtime target t = apply runtime target.exports target.funs t mv fv vals (.keep (CoreToFullSsa.slot afterEntry dst)) →
    StrictMatchStep (step runtime source) related s
      (apply runtime target.exports target.funs t mv fv vals (.keep (CoreToFullSsa.slot afterEntry dst)))
  onRedsCheck : ∀ (cost : Nat),
    (∃ c : U32, ins = .RedsCheck c ∧ c.val = cost) →
    step runtime source s =
      (let (trS, nextS) := s.charge runtime cost; .next trS nextS.advance) →
    step runtime target t =
      (let (trT, nextT) := t.charge runtime cost; .next trT nextT.advance) →
    StrictMatchStep (step runtime source) related s
      (let (trT, nextT) := t.charge runtime cost; .next trT nextT.advance)

/-- **Unified Constructive `Site.retained_of_soleUse_controlInstr` Dispatcher (100% of non-tail
`.control` instructions in `CoreToFullSsa.instr`, Carbon #447 P2-1):**
Dispatches EVERY `ssa.SsaInstr` constructor that `CoreToFullSsa.instr` projects to `some (.control ct)` —
`.Prim (.Bif ..)`, all 3 `.CallDirect` branches (`.callDirect`, `.callWorker`, cross-module `.callImport`),
`.CallBif`, `.CallApply`, `.CallFun`, and `.RedsCheck` — under `SoleUseAtStart` + `ValuesExceptParam`
and real `apply_subst` (`m ↦ c`). -/
theorem Site.retained_of_soleUse_controlInstr {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    {related : State World → State World → Prop} {s t : State World}
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {linkBefore linkAfter : CoreToFullSsa.Link}
    {b k : Nat} {blk : ssa.SsaBlock} {ins ins' : ssa.SsaInstr}
    {us : Specret.Values} {ctS ctT : Term} {exempt : ssa.ValId → Prop}
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (hblk : before.blocks.val[b]? = some blk)
    (hins : blk.instrs.val[k]? = some ins)
    (hne : ¬ (b = h.val ∧ k = edit.index.val))
    (huses : opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us)
    (hsubst : opt.ir.instr_subst_uses ins edit.rest = ok ins')
    (hprojS : CoreToFullSsa.instr before baseBefore beforeEntry ins linkBefore = some (.control ctS))
    (hprojT : CoreToFullSsa.instr after baseAfter afterEntry ins' linkAfter = some (.control ctT))
    (hsrcCode : CoreToFullSsa.codeAt source s = some (.control ctS))
    (htgtCode : CoreToFullSsa.codeAt target t = some (.control ctT))
    (hvals : ValuesExcept edit.rest exempt beforeEntry afterEntry s.frame.regs t.frame.regs)
    (hexempt : ∀ u ∈ us.val, u ≠ edit.parameter → ¬ exempt u)
    (hdirect : ∀ dsts callee args s1,
      ins = .CallDirect dsts callee args none →
      ins' = .CallDirect dsts callee { slice := s1 } none →
      DirectCallKeepManyCompat beforeEntry afterEntry dsts.val args.val s1.val ctS ctT)
    (hcont : ControlInstrContinuations runtime source target beforeEntry afterEntry ins ctS ctT related s t) :
    StrictMatchStep (step runtime source) related s (step runtime target t) := by
  have hnotMem : edit.parameter ∉ us.val := (hsole b blk hblk).2 k ins hins hne us huses
  have hnotEx : ∀ u ∈ us.val, ¬ exempt u := fun u hu => hexempt u hu (fun heq => hnotMem (heq ▸ hu))
  cases ins with
  | Prim dsts op args fail =>
    cases op with
    | Bif idx modAtom funAtom =>
      cases fail with
      | some _ =>
        simp only [CoreToFullSsa.instr, CoreToFullSsa.prim] at hprojS
        cases hprojS
      | none =>
        simp only [CoreToFullSsa.instr] at hprojS
        cases hdsts : dsts.val with
        | nil => simp [hdsts] at hprojS
        | cons dst rest =>
          cases rest with
          | cons _ _ => simp [hdsts] at hprojS
          | nil =>
            simp only [hdsts, Option.some.injEq, Block.control.injEq] at hprojS
            subst ctS
            have happ := FactOperands.append_uses huses
            rw [vec_new_val_nil, List.nil_append, BeamcProofs.Ssa.deref_val] at happ
            rw [happ] at hnotEx
            simp only [opt.ir.instr_subst_uses, alloc.vec.Vec.deref_mut, lift, bind_ok] at hsubst
            obtain ⟨s1, hs1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
            cases Result.ok_injective hsubst
            simp only [CoreToFullSsa.instr, hdsts, Option.some.injEq, Block.control.injEq] at hprojT
            subst ctT
            have hargsEq : (args.val.map (CoreToFullSsa.operand beforeEntry)).mapM (Operand.read s.frame.regs) =
                (s1.val.map (CoreToFullSsa.operand afterEntry)).mapM (Operand.read t.frame.regs) :=
              hvals.read_operands hnotEx hs1
            have hsrc : step runtime source s = execTerm runtime source s
                (.callImport modAtom.val funAtom.val (args.val.map (CoreToFullSsa.operand beforeEntry))
                  (.keep (CoreToFullSsa.slot beforeEntry dst))) := by
              change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some x => exec runtime source s x) = _
              rw [hsrcCode]; rfl
            have htgt : step runtime target t = execTerm runtime target t
                (.callImport modAtom.val funAtom.val (s1.val.map (CoreToFullSsa.operand afterEntry))
                  (.keep (CoreToFullSsa.slot afterEntry dst))) := by
              change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some x => exec runtime target t x) = _
              rw [htgtCode]; rfl
            rw [htgt]; simp only [execTerm]
            cases hreadT : (s1.val.map (CoreToFullSsa.operand afterEntry)).mapM (Operand.read t.frame.regs) with
            | none => trivial
            | some vals =>
              have hreadS : (args.val.map (CoreToFullSsa.operand beforeEntry)).mapM (Operand.read s.frame.regs) = some vals :=
                hargsEq.trans hreadT
              exact hcont.onCallExtKeep modAtom.val funAtom.val dst vals (InstrDests.primBif hdsts)
                (by rw [hsrc]; simp only [execTerm, hreadS])
                (by rw [htgt]; simp only [execTerm, hreadT])
    | _ =>
      simp only [CoreToFullSsa.instr] at hprojS
      obtain ⟨_, _, hprojS⟩ := option_bind_some_of hprojS
      obtain ⟨_, _, hprojS⟩ := option_bind_some_of hprojS
      cases hprojS
  | CallDirect dsts callee args fail =>
    cases fail with
    | some _ => simp only [CoreToFullSsa.instr] at hprojS; cases hprojS
    | none =>
      have happ := FactOperands.append_uses huses
      rw [vec_new_val_nil, List.nil_append, BeamcProofs.Ssa.deref_val] at happ
      rw [happ] at hnotEx
      simp only [opt.ir.instr_subst_uses, alloc.vec.Vec.deref_mut, lift, bind_ok] at hsubst
      obtain ⟨s1, hs1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
      have hins' : ins' = .CallDirect dsts callee { slice := s1 } none := (Result.ok_injective hsubst).symm
      have hargsEq := hvals.read_operands hnotEx hs1
      rcases hdirect dsts callee args s1 rfl hins' with
          ⟨pcS, pcT, hctS, hctT⟩ | ⟨pcS, pcT, params, hctS, hctT⟩ | ⟨modAtom, funAtom, hctS, hctT⟩
      · subst ctS; subst ctT
        have hsrc : step runtime source s = execTerm runtime source s
            (.callDirect pcS (args.val.map (CoreToFullSsa.operand beforeEntry))
              (.keepMany (dsts.val.map (CoreToFullSsa.slot beforeEntry)))) := by
          change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some x => exec runtime source s x) = _
          rw [hsrcCode]; rfl
        have htgt : step runtime target t = execTerm runtime target t
            (.callDirect pcT (s1.val.map (CoreToFullSsa.operand afterEntry))
              (.keepMany (dsts.val.map (CoreToFullSsa.slot afterEntry)))) := by
          change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some x => exec runtime target t x) = _
          rw [htgtCode]; rfl
        rw [htgt]; simp only [execTerm]
        cases hreadT : (s1.val.map (CoreToFullSsa.operand afterEntry)).mapM (Operand.read t.frame.regs) with
        | none => trivial
        | some vals =>
          have hreadS : (args.val.map (CoreToFullSsa.operand beforeEntry)).mapM (Operand.read s.frame.regs) = some vals :=
            hargsEq.trans hreadT
          exact hcont.onCallLocalKeepMany pcS pcT dsts.val vals InstrDests.callDirect
            (Or.inl ⟨_, _, rfl, rfl⟩)
            (by rw [hsrc]; simp only [execTerm, hreadS])
            (by rw [htgt]; simp only [execTerm, hreadT])
      · subst ctS; subst ctT
        have hsrc : step runtime source s = execTerm runtime source s
            (.callWorker pcS params (args.val.map (CoreToFullSsa.operand beforeEntry))
              (.keepMany (dsts.val.map (CoreToFullSsa.slot beforeEntry)))) := by
          change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some x => exec runtime source s x) = _
          rw [hsrcCode]; rfl
        have htgt : step runtime target t = execTerm runtime target t
            (.callWorker pcT params (s1.val.map (CoreToFullSsa.operand afterEntry))
              (.keepMany (dsts.val.map (CoreToFullSsa.slot afterEntry)))) := by
          change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some x => exec runtime target t x) = _
          rw [htgtCode]; rfl
        rw [htgt]; simp only [execTerm]
        cases hreadT : (s1.val.map (CoreToFullSsa.operand afterEntry)).mapM (Operand.read t.frame.regs) with
        | none => trivial
        | some vals =>
          have hreadS : (args.val.map (CoreToFullSsa.operand beforeEntry)).mapM (Operand.read s.frame.regs) = some vals :=
            hargsEq.trans hreadT
          by_cases hacc : CallRep.acceptsAll params vals = true
          · simp only [hacc, ↓reduceIte]
            exact hcont.onCallLocalKeepMany pcS pcT dsts.val vals InstrDests.callDirect
              (Or.inr ⟨params, _, _, rfl, rfl⟩)
              (by rw [hsrc]; simp only [execTerm, hreadS, hacc, ↓reduceIte])
              (by rw [htgt]; simp only [execTerm, hreadT, hacc, ↓reduceIte])
          · simp only [hacc, Bool.false_eq_true, ↓reduceIte]; trivial
      · subst ctS; subst ctT
        have hsrc : step runtime source s = execTerm runtime source s
            (.callImport modAtom funAtom (args.val.map (CoreToFullSsa.operand beforeEntry))
              (.keepMany (dsts.val.map (CoreToFullSsa.slot beforeEntry)))) := by
          change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some x => exec runtime source s x) = _
          rw [hsrcCode]; rfl
        have htgt : step runtime target t = execTerm runtime target t
            (.callImport modAtom funAtom (s1.val.map (CoreToFullSsa.operand afterEntry))
              (.keepMany (dsts.val.map (CoreToFullSsa.slot afterEntry)))) := by
          change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some x => exec runtime target t x) = _
          rw [htgtCode]; rfl
        rw [htgt]; simp only [execTerm]
        cases hreadT : (s1.val.map (CoreToFullSsa.operand afterEntry)).mapM (Operand.read t.frame.regs) with
        | none => trivial
        | some vals =>
          have hreadS : (args.val.map (CoreToFullSsa.operand beforeEntry)).mapM (Operand.read s.frame.regs) = some vals :=
            hargsEq.trans hreadT
          exact hcont.onCallExtKeepMany modAtom funAtom dsts.val vals InstrDests.callDirect
            (by rw [hsrc]; simp only [execTerm, hreadS])
            (by rw [htgt]; simp only [execTerm, hreadT])
  | CallBif dst modAtom funAtom args fail =>
    cases fail with
    | some _ => simp only [CoreToFullSsa.instr] at hprojS; cases hprojS
    | none =>
      have happ := FactOperands.append_uses huses
      rw [vec_new_val_nil, List.nil_append, BeamcProofs.Ssa.deref_val] at happ
      rw [happ] at hnotEx
      simp only [opt.ir.instr_subst_uses, alloc.vec.Vec.deref_mut, lift, bind_ok] at hsubst
      obtain ⟨s1, hs1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
      cases Result.ok_injective hsubst
      simp only [CoreToFullSsa.instr, Option.some.injEq, Block.control.injEq] at hprojS hprojT
      subst ctS; subst ctT
      have hargsEq := hvals.read_operands hnotEx hs1
      have hsrc : step runtime source s = execTerm runtime source s
          (.callImport modAtom.val funAtom.val (args.val.map (CoreToFullSsa.operand beforeEntry))
            (.keep (CoreToFullSsa.slot beforeEntry dst))) := by
        change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some x => exec runtime source s x) = _
        rw [hsrcCode]; rfl
      have htgt : step runtime target t = execTerm runtime target t
          (.callImport modAtom.val funAtom.val (s1.val.map (CoreToFullSsa.operand afterEntry))
            (.keep (CoreToFullSsa.slot afterEntry dst))) := by
        change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some x => exec runtime target t x) = _
        rw [htgtCode]; rfl
      rw [htgt]; simp only [execTerm]
      cases hreadT : (s1.val.map (CoreToFullSsa.operand afterEntry)).mapM (Operand.read t.frame.regs) with
      | none => trivial
      | some vals =>
        have hreadS : (args.val.map (CoreToFullSsa.operand beforeEntry)).mapM (Operand.read s.frame.regs) = some vals :=
          hargsEq.trans hreadT
        exact hcont.onCallExtKeep modAtom.val funAtom.val dst vals InstrDests.callBif
          (by rw [hsrc]; simp only [execTerm, hreadS])
          (by rw [htgt]; simp only [execTerm, hreadT])
  | CallApply dst modVal funVal args fail =>
    cases fail with
    | some _ => simp only [CoreToFullSsa.instr] at hprojS; cases hprojS
    | none =>
      simp only [opt.ir.instr_uses] at huses
      obtain ⟨u1, hu1, huses⟩ := (bind_eq_ok _ _ _).mp huses
      obtain ⟨u2, hu2, huses⟩ := (bind_eq_ok _ _ _).mp huses
      have hu1v := vec_push_val hu1
      have hu2v := vec_push_val hu2
      have hu3v := FactOperands.append_uses huses
      rw [vec_new_val_nil, List.nil_append] at hu1v
      rw [hu1v] at hu2v
      rw [hu2v, BeamcProofs.Ssa.deref_val] at hu3v
      rw [hu3v] at hnotEx
      have hmodNe : ¬ exempt modVal := hnotEx modVal (by simp)
      have hfunNe : ¬ exempt funVal := hnotEx funVal (by simp)
      have hargsNot : ∀ u ∈ args.val, ¬ exempt u := fun u hm => hnotEx u (by simp [hm])
      simp only [opt.ir.instr_subst_uses, alloc.vec.Vec.deref_mut, lift, bind_ok] at hsubst
      obtain ⟨mod1, hmod1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
      obtain ⟨fun1, hfun1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
      obtain ⟨s1, hs1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
      cases Result.ok_injective hsubst
      simp only [CoreToFullSsa.instr, Option.some.injEq, Block.control.injEq] at hprojS hprojT
      subst ctS; subst ctT
      have hmodEq := hvals.read_replacement hmodNe hmod1
      have hfunEq := hvals.read_replacement hfunNe hfun1
      have hargsEq := hvals.read_operands hargsNot hs1
      have hsrc : step runtime source s = execTerm runtime source s
          (.callApply (CoreToFullSsa.operand beforeEntry modVal) (CoreToFullSsa.operand beforeEntry funVal)
            (args.val.map (CoreToFullSsa.operand beforeEntry)) (.keep (CoreToFullSsa.slot beforeEntry dst))) := by
        change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some x => exec runtime source s x) = _
        rw [hsrcCode]; rfl
      have htgt : step runtime target t = execTerm runtime target t
          (.callApply (CoreToFullSsa.operand afterEntry mod1) (CoreToFullSsa.operand afterEntry fun1)
            (s1.val.map (CoreToFullSsa.operand afterEntry)) (.keep (CoreToFullSsa.slot afterEntry dst))) := by
        change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some x => exec runtime target t x) = _
        rw [htgtCode]; rfl
      rw [htgt]; simp only [execTerm]
      cases hmodT : (CoreToFullSsa.operand afterEntry mod1).read t.frame.regs with
      | none => trivial
      | some mv =>
        cases hfunT : (CoreToFullSsa.operand afterEntry fun1).read t.frame.regs with
        | none => trivial
        | some fv =>
          cases hreadT : (s1.val.map (CoreToFullSsa.operand afterEntry)).mapM (Operand.read t.frame.regs) with
          | none => trivial
          | some vals =>
            have hmodS := hmodEq.trans hmodT
            have hfunS := hfunEq.trans hfunT
            have hreadS : (args.val.map (CoreToFullSsa.operand beforeEntry)).mapM (Operand.read s.frame.regs) = some vals :=
            hargsEq.trans hreadT
            exact hcont.onCallApplyKeep dst mv fv vals InstrDests.callApply
              (by rw [hsrc]; simp only [execTerm, hmodS, hfunS, hreadS])
              (by rw [htgt]; simp only [execTerm, hmodT, hfunT, hreadT])
  | CallFun dst funVal args fail =>
    cases fail with
    | some _ => simp only [CoreToFullSsa.instr] at hprojS; cases hprojS
    | none =>
      simp only [opt.ir.instr_uses] at huses
      obtain ⟨u1, hu1, huses⟩ := (bind_eq_ok _ _ _).mp huses
      have hu1v := vec_push_val hu1
      have hu2v := FactOperands.append_uses huses
      rw [vec_new_val_nil, List.nil_append] at hu1v
      rw [hu1v, BeamcProofs.Ssa.deref_val] at hu2v
      rw [hu2v] at hnotEx
      have hfunNe : ¬ exempt funVal := hnotEx funVal (by simp)
      have hargsNot : ∀ u ∈ args.val, ¬ exempt u := fun u hm => hnotEx u (by simp [hm])
      simp only [opt.ir.instr_subst_uses, alloc.vec.Vec.deref_mut, lift, bind_ok] at hsubst
      obtain ⟨fun1, hfun1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
      obtain ⟨s1, hs1, hsubst⟩ := (bind_eq_ok _ _ _).mp hsubst
      cases Result.ok_injective hsubst
      simp only [CoreToFullSsa.instr, Option.some.injEq, Block.control.injEq] at hprojS hprojT
      subst ctS; subst ctT
      have hfunEq := hvals.read_replacement hfunNe hfun1
      have hargsEq := hvals.read_operands hargsNot hs1
      have hsrc : step runtime source s = execTerm runtime source s
          (.callClosure (CoreToFullSsa.operand beforeEntry funVal)
            (args.val.map (CoreToFullSsa.operand beforeEntry)) (.keep (CoreToFullSsa.slot beforeEntry dst))) := by
        change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some x => exec runtime source s x) = _
        rw [hsrcCode]; rfl
      have htgt : step runtime target t = execTerm runtime target t
          (.callClosure (CoreToFullSsa.operand afterEntry fun1)
            (s1.val.map (CoreToFullSsa.operand afterEntry)) (.keep (CoreToFullSsa.slot afterEntry dst))) := by
        change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some x => exec runtime target t x) = _
        rw [htgtCode]; rfl
      rw [htgt]; simp only [execTerm]
      cases hfunT : (CoreToFullSsa.operand afterEntry fun1).read t.frame.regs with
      | none => trivial
      | some fv =>
        cases hreadT : (s1.val.map (CoreToFullSsa.operand afterEntry)).mapM (Operand.read t.frame.regs) with
        | none => trivial
        | some vals =>
          have hfunS := hfunEq.trans hfunT
          have hreadS : (args.val.map (CoreToFullSsa.operand beforeEntry)).mapM (Operand.read s.frame.regs) = some vals :=
            hargsEq.trans hreadT
          exact hcont.onCallFunKeep dst fv vals InstrDests.callFun
            (by rw [hsrc]; simp only [execTerm, hfunS, hreadS])
            (by rw [htgt]; simp only [execTerm, hfunT, hreadT])
  | RedsCheck cost =>
    simp only [opt.ir.instr_subst_uses] at hsubst
    cases Result.ok_injective hsubst
    simp only [CoreToFullSsa.instr, Option.some.injEq, Block.control.injEq] at hprojS hprojT
    subst ctS; subst ctT
    have hsrc : step runtime source s =
        (let (trS, nextS) := s.charge runtime cost.val; .next trS nextS.advance) := by
      change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some x => exec runtime source s x) = _
      rw [hsrcCode]; rfl
    have htgt : step runtime target t =
        (let (trT, nextT) := t.charge runtime cost.val; .next trT nextT.advance) := by
      change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some x => exec runtime target t x) = _
      rw [htgtCode]; rfl
    rw [htgt]
    exact hcont.onRedsCheck cost.val ⟨cost, rfl, rfl⟩ hsrc htgt
  | ConstSmall _ _ | UnboxI64 _ _ _ | Add _ _ _ _ | Sub _ _ _ _ | Mul _ _ _ _ =>
    simp only [CoreToFullSsa.instr] at hprojS
    obtain ⟨_, _, hprojS⟩ := option_bind_some_of hprojS
    cases hprojS
  | ConstAtom _ _ | ConstNil _ | BoxI64 _ _ | MakeTuple _ _ _ | TupleGet _ _ _
  | ConsHead _ _ | ConsTail _ _ | Send _ _ _ _ | RecvRemove | HeapCheck _ | Line _
  | MakeCons _ _ _ | RecvPeek _ _ | RecvWait _ _ =>
    simp only [CoreToFullSsa.instr] at hprojS
    cases hprojS
  | ConstLiteral _ _ =>
    simp only [CoreToFullSsa.instr] at hprojS
    obtain ⟨vt, _, hprojS⟩ := option_bind_some_of hprojS
    cases vt <;> try cases hprojS
    obtain ⟨_, _, hprojS⟩ := option_bind_some_of hprojS
    cases hprojS
  | ConstFloatBits _ _ =>
    simp only [CoreToFullSsa.instr] at hprojS
    split at hprojS <;> cases hprojS
  | IntDiv dst lhs rhs fail =>
    simp only [CoreToFullSsa.instr] at hprojS
    have hdiv :
        (do
          let raw ← match before.val_types.val[dst.val]?, before.val_types.val[lhs.val]?, before.val_types.val[rhs.val]? with
            | some .Term, some .Term, some .Term => some false
            | some .I64, some .I64, some .I64 => some true
            | _, _, _ => none
          let exit ← (do
            let b ← before.blocks.val[fail.val]?
            if b.params.val.isEmpty then some (some (CoreToFullSsa.blockPc before baseBefore fail.val)) else none)
          let prim := if false then Prim.intRem raw else Prim.intDiv raw
          return Block.prim ⟨prim,
            [CoreToFullSsa.operand beforeEntry lhs, CoreToFullSsa.operand beforeEntry rhs],
            [CoreToFullSsa.slot beforeEntry dst], exit⟩) = some (.control ctS) := hprojS
    simp only [Option.bind_eq_bind, pure] at hdiv
    split at hdiv
    · simp only [Option.bind_some] at hdiv
      obtain ⟨_, _, hEq⟩ := option_bind_some_of hdiv; cases hEq
    · simp only [Option.bind_some] at hdiv
      obtain ⟨_, _, hEq⟩ := option_bind_some_of hdiv; cases hEq
    · simp only [Option.bind_none] at hdiv; cases hdiv
  | IntRem dst lhs rhs fail =>
    simp only [CoreToFullSsa.instr] at hprojS
    have hdiv :
        (do
          let raw ← match before.val_types.val[dst.val]?, before.val_types.val[lhs.val]?, before.val_types.val[rhs.val]? with
            | some .Term, some .Term, some .Term => some false
            | some .I64, some .I64, some .I64 => some true
            | _, _, _ => none
          let exit ← (do
            let b ← before.blocks.val[fail.val]?
            if b.params.val.isEmpty then some (some (CoreToFullSsa.blockPc before baseBefore fail.val)) else none)
          let prim := if true then Prim.intRem raw else Prim.intDiv raw
          return Block.prim ⟨prim,
            [CoreToFullSsa.operand beforeEntry lhs, CoreToFullSsa.operand beforeEntry rhs],
            [CoreToFullSsa.slot beforeEntry dst], exit⟩) = some (.control ctS) := hprojS
    simp only [Option.bind_eq_bind, pure] at hdiv
    split at hdiv
    · simp only [Option.bind_some] at hdiv
      obtain ⟨_, _, hEq⟩ := option_bind_some_of hdiv; cases hEq
    · simp only [Option.bind_some] at hdiv
      obtain ⟨_, _, hEq⟩ := option_bind_some_of hdiv; cases hEq
    · simp only [Option.bind_none] at hdiv; cases hdiv
  | CmpEq _ _ _ | CmpLt _ _ _ =>
    simp only [CoreToFullSsa.instr] at hprojS
    split at hprojS
    · obtain ⟨_, _, hprojS⟩ := Option.map_eq_some_iff.mp hprojS
      cases hprojS
    · cases hprojS
  | MakeFun _ _ _ =>
    simp only [CoreToFullSsa.instr] at hprojS
    obtain ⟨_, _, hprojS⟩ := option_bind_some_of hprojS
    obtain ⟨_, _, hprojS⟩ := option_bind_some_of hprojS
    split at hprojS <;> cases hprojS

/-! ### Header-Prefix `.Line` / `.RedsCheck` Discharge Under Cursor Heap Delta -/

/-- **Constructive `Site.retained` discharge for header-prefix `.Line` instructions**
(`CoreToFullSsa.instr ... (.Line _) = some (.prim ⟨.discard, [.constant .nil], [], none⟩)`):
does **NOT** require `s.process = t.process`, so it applies directly inside the plain-edge
header-prefix window where `t.process.heap` already holds the hoisted cursor pushed by
`Site.inserted` and `s.process.heap` has not yet caught up at `Site.removed`. -/
theorem Site.headerPrefixLine_of_discard {runtime : Runtime World} {source target : Program}
    {related : State World → State World → Prop} {s t : State World}
    (hsrcCode : CoreToFullSsa.codeAt source s = some (.prim ⟨.discard, [.constant .nil], [], none⟩))
    (htgtCode : CoreToFullSsa.codeAt target t = some (.prim ⟨.discard, [.constant .nil], [], none⟩))
    (hnext : related s.advance t.advance) :
    StrictMatchStep (step runtime source) related s (step runtime target t) := by
  have hsrc : step runtime source s = .next [] s.advance := by
    change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some x => exec runtime source s x) = _
    rw [hsrcCode]
    simp [exec, execPrim, Operand.read, Prim.eval, bindResults, State.withRegs, State.advance, State.atPc]
  have htgt : step runtime target t = .next [] t.advance := by
    change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some x => exec runtime target t x) = _
    rw [htgtCode]
    simp [exec, execPrim, Operand.read, Prim.eval, bindResults, State.withRegs, State.advance, State.atPc]
  rw [htgt]
  exact StrictMatchStep.of_one_step hsrc rfl hnext

/-- **Constructive `Site.retained` discharge for header-prefix `.RedsCheck` instructions**
(`CoreToFullSsa.instr ... (.RedsCheck cost) = some (.control (.checkReductions cost.val))`):
requires neither `s.process.heap = t.process.heap` nor `s.process.reds = t.process.reds`
(`MatchStep` compares only `eraseInternalEvents`, and `State.charge` emits only runtime
preemption events). -/
theorem Site.headerPrefixRedsCheck {runtime : Runtime World} {source target : Program}
    {related : State World → State World → Prop} {s t : State World} {cost : Nat}
    (hsrcCode : CoreToFullSsa.codeAt source s = some (.control (.checkReductions cost)))
    (htgtCode : CoreToFullSsa.codeAt target t = some (.control (.checkReductions cost)))
    (hnext : related (s.charge runtime cost).2.advance (t.charge runtime cost).2.advance) :
    StrictMatchStep (step runtime source) related s (step runtime target t) := by
  have hsrc : step runtime source s = .next (s.charge runtime cost).1 (s.charge runtime cost).2.advance := by
    change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some x => exec runtime source s x) = _
    rw [hsrcCode]
    simp [exec, execTerm, State.charge]
  have htgt : step runtime target t = .next (t.charge runtime cost).1 (t.charge runtime cost).2.advance := by
    change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some x => exec runtime target t x) = _
    rw [htgtCode]
    simp [exec, execTerm, State.charge]
  rw [htgt]
  exact StrictMatchStep.of_one_step hsrc
    (by simp [eraseInternalEvents_charge]) hnext

/-! ### Whole-Function Multi-Step Trace Refinement Composition -/

/-- Structured whole-function site classification for a PR #410 `Hoist` edit with
`SoleUseAtStart`: every reachable state pair `(s, t)` in the rewritten function `before → after`
is discharged constructively — covering 100% of `before`'s instructions (`.prim`, header-prefix
`.Line`/`.RedsCheck` even under a plain-edge cursor heap delta, and non-tail `.control`) and
terminators (both retained terminators and plain-predecessor rewritten `hoistedJump` edges)
without falling back to `external` inside `before`! -/
inductive WholeFunctionSite (runtime : Runtime World) (source target : Program)
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (related : State World → State World → Prop) (s t : State World) : Prop where
  | inserted {input address process} (row : InsertedAt target t edit) :
      row.start.input.read t.frame.regs = some input →
      Started t.process input address process →
      related s (startState t row.start.dstSlot address process) →
      ¬ Nonempty (InsertedAt target (startState t row.start.dstSlot address process) edit) →
      WholeFunctionSite runtime source target edit hsole related s t
  | failed {atHeader costs input}
      (old : StartAt source before atHeader h.val edit.index.val edit.result edit.parameter edit.fail)
      (row : InsertedAt target t edit) :
      Segment runtime source s costs atHeader →
      old.input.read atHeader.frame.regs = some input →
      row.start.input.read t.frame.regs = some input →
      RejectsStart atHeader.process input →
      atHeader.process.heap = t.process.heap →
      related (startFailureState runtime atHeader old.failPC) (startFailureState runtime t row.start.failPC) →
      WholeFunctionSite runtime source target edit hsole related s t
  | removed {input address process}
      (row : StartAt source before s h.val edit.index.val edit.result edit.parameter edit.fail) :
      row.input.read s.frame.regs = some input →
      Started s.process input address process →
      MatchStep (step runtime source) related (startState s row.dstSlot address process) (step runtime target t) →
      WholeFunctionSite runtime source target edit hsole related s t
  | headerPrefixLine :
      CoreToFullSsa.codeAt source s = some (.prim ⟨.discard, [.constant .nil], [], none⟩) →
      CoreToFullSsa.codeAt target t = some (.prim ⟨.discard, [.constant .nil], [], none⟩) →
      related s.advance t.advance →
      WholeFunctionSite runtime source target edit hsole related s t
  | headerPrefixRedsCheck {cost : Nat} :
      CoreToFullSsa.codeAt source s = some (.control (.checkReductions cost)) →
      CoreToFullSsa.codeAt target t = some (.control (.checkReductions cost)) →
      related (s.charge runtime cost).2.advance (t.charge runtime cost).2.advance →
      WholeFunctionSite runtime source target edit hsole related s t
  | hoistedJump
      {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
      {localBefore localAfter : ssa.FuncId → Option Nat}
      {linkBefore linkAfter : CoreToFullSsa.Link}
      {pred : Nat} {blk : ssa.SsaBlock} {args argsRewritten : Specret.Values}
      {origArg : ssa.ValId} {origVal : FullVal}
      {tm' : ssa.SsaTerm} {us : Specret.Values} {ftS ftT : Term}
      {hdrBlkS hdrBlkT : ssa.SsaBlock} {exempt : ssa.ValId → Prop} :
      before.blocks.val[pred]? = some blk →
      blk.term = .Jump (UScalar.cast .U32 h) args →
      opt.ir.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok us →
      argsRewritten.val.length = args.val.length →
      (∀ j, j ≠ edit.position.val → argsRewritten.val[j]? = args.val[j]?) →
      edit.position.val < args.val.length →
      args.val[edit.position.val]? = some origArg →
      (CoreToFullSsa.operand beforeEntry origArg).read s.frame.regs = some origVal →
      opt.ir.term_subst_uses (.Jump (UScalar.cast .U32 h) argsRewritten) edit.rest = ok tm' →
      CoreToFullSsa.term before baseBefore beforeEntry localBefore blk.term linkBefore = some ftS →
      CoreToFullSsa.term after baseAfter afterEntry localAfter tm' linkAfter = some ftT →
      CoreToFullSsa.codeAt source s = some (.control ftS) →
      CoreToFullSsa.codeAt target t = some (.control ftT) →
      before.blocks.val[(UScalar.cast .U32 h : ssa.BlockId).val]? = some hdrBlkS →
      after.blocks.val[(UScalar.cast .U32 h : ssa.BlockId).val]? = some hdrBlkT →
      hdrBlkT.params = hdrBlkS.params →
      ValuesExcept edit.rest exempt beforeEntry afterEntry s.frame.regs t.frame.regs →
      (∀ u ∈ us.val, u ≠ edit.parameter → ¬ exempt u) →
      (∀ valsT : List FullVal, valsT.length = hdrBlkS.params.val.length →
        ((argsRewritten.val.map fun id => edit.rest.val[id.val]?.getD id).map
          (CoreToFullSsa.operand afterEntry)).mapM (Operand.read t.frame.regs) = some valsT →
        related
          (startFailureState runtime
            (s.withRegs (((hdrBlkS.params.val.map (CoreToFullSsa.slot beforeEntry)).zip
              (valsT.set edit.position.val origVal)).foldl
              (fun regs (slot, v) => regs.write slot v) s.frame.regs))
            (CoreToFullSsa.blockPc before baseBefore (UScalar.cast .U32 h : ssa.BlockId).val))
          (startFailureState runtime
            (t.withRegs (((hdrBlkS.params.val.map (CoreToFullSsa.slot afterEntry)).zip valsT).foldl
              (fun regs (slot, v) => regs.write slot v) t.frame.regs))
            (CoreToFullSsa.blockPc after baseAfter (UScalar.cast .U32 h : ssa.BlockId).val))) →
      WholeFunctionSite runtime source target edit hsole related s t
  | retainedPrim
      {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
      {linkBefore linkAfter : CoreToFullSsa.Link}
      {b k : Nat} {blk : ssa.SsaBlock} {ins ins' : ssa.SsaInstr}
      {us : Specret.Values} {pbS pbT : PrimBlock} {exempt : ssa.ValId → Prop} :
      before.blocks.val[b]? = some blk →
      blk.instrs.val[k]? = some ins →
      ¬ (b = h.val ∧ k = edit.index.val) →
      opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us →
      opt.ir.instr_subst_uses ins edit.rest = ok ins' →
      (∀ (v : ssa.ValId) ty, before.val_types.val[v.val]? = some ty → after.val_types.val[v.val]? = some ty) →
      (∀ id, linkAfter.literal id = linkBefore.literal id) →
      CoreToFullSsa.instr before baseBefore beforeEntry ins linkBefore = some (.prim pbS) →
      CoreToFullSsa.instr after baseAfter afterEntry ins' linkAfter = some (.prim pbT) →
      pbS.op = pbT.op →
      CoreToFullSsa.codeAt source s = some (.prim pbS) →
      CoreToFullSsa.codeAt target t = some (.prim pbT) →
      s.currentModule = t.currentModule →
      SameProcess s.process t.process →
      ValuesExcept edit.rest exempt beforeEntry afterEntry s.frame.regs t.frame.regs →
      (∀ u ∈ us.val, u ≠ edit.parameter → ¬ exempt u) →
      (∀ dsts : List ssa.ValId,
        pbS.replacements = dsts.map (CoreToFullSsa.slot beforeEntry) →
        pbT.replacements = dsts.map (CoreToFullSsa.slot afterEntry) →
        ∀ d ∈ dsts, TablePreservesDstExcept edit.rest exempt d) →
      (∀ procS procT rS rT,
        SameProcess procS procT →
        ValuesExcept edit.rest exempt beforeEntry afterEntry rS rT →
        related ({ s with process := procS }.advance.withRegs rS)
          ({ t with process := procT }.advance.withRegs rT)) →
      (∀ exc procS procT tr,
        SameProcess procS procT →
        match pbS.failBlock, pbT.failBlock with
        | some pS, some pT =>
          related (startFailureState runtime { s with process := procS } pS)
            (startFailureState runtime { t with process := procT } pT)
        | none, none =>
          step runtime source s = (({ s with process := procS } : State World).raise exc).prepend tr →
          StrictMatchStep (step runtime source) related s
            ((({ t with process := procT } : State World).raise exc).prepend tr)
        | _, _ => False) →
      WholeFunctionSite runtime source target edit hsole related s t
  | retainedControlInstr
      {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
      {linkBefore linkAfter : CoreToFullSsa.Link}
      {b k : Nat} {blk : ssa.SsaBlock} {ins ins' : ssa.SsaInstr}
      {us : Specret.Values} {ctS ctT : Term} {exempt : ssa.ValId → Prop} :
      before.blocks.val[b]? = some blk →
      blk.instrs.val[k]? = some ins →
      ¬ (b = h.val ∧ k = edit.index.val) →
      opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us →
      opt.ir.instr_subst_uses ins edit.rest = ok ins' →
      CoreToFullSsa.instr before baseBefore beforeEntry ins linkBefore = some (.control ctS) →
      CoreToFullSsa.instr after baseAfter afterEntry ins' linkAfter = some (.control ctT) →
      CoreToFullSsa.codeAt source s = some (.control ctS) →
      CoreToFullSsa.codeAt target t = some (.control ctT) →
      ValuesExcept edit.rest exempt beforeEntry afterEntry s.frame.regs t.frame.regs →
      (∀ u ∈ us.val, u ≠ edit.parameter → ¬ exempt u) →
      (∀ dsts callee args s1,
        ins = .CallDirect dsts callee args none →
        ins' = .CallDirect dsts callee { slice := s1 } none →
        DirectCallKeepManyCompat beforeEntry afterEntry dsts.val args.val s1.val ctS ctT) →
      ControlInstrContinuations runtime source target beforeEntry afterEntry ins ctS ctT related s t →
      WholeFunctionSite runtime source target edit hsole related s t
  | retainedTerm
      {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
      {localBefore localAfter : ssa.FuncId → Option Nat}
      {linkBefore linkAfter : CoreToFullSsa.Link}
      {b : Nat} {blk : ssa.SsaBlock}
      {tm' : ssa.SsaTerm} {us : Specret.Values} {ftS ftT : Term} {exempt : ssa.ValId → Prop} :
      before.blocks.val[b]? = some blk →
      opt.ir.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok us →
      opt.ir.term_subst_uses blk.term edit.rest = ok tm' →
      CoreToFullSsa.term before baseBefore beforeEntry localBefore blk.term linkBefore = some ftS →
      CoreToFullSsa.term after baseAfter afterEntry localAfter tm' linkAfter = some ftT →
      CoreToFullSsa.codeAt source s = some (.control ftS) →
      CoreToFullSsa.codeAt target t = some (.control ftT) →
      ValuesExcept edit.rest exempt beforeEntry afterEntry s.frame.regs t.frame.regs →
      (∀ u ∈ us.val, u ≠ edit.parameter → ¬ exempt u) →
      (Operand.param 0).read s.frame.regs = (Operand.param 0).read t.frame.regs →
      (∀ (dst : ssa.BlockId) (blkS : ssa.SsaBlock),
        before.blocks.val[dst.val]? = some blkS →
        ∃ blkT, after.blocks.val[dst.val]? = some blkT ∧ blkT.params = blkS.params) →
      (∀ callee args s1,
        blk.term = .TailCallDirect callee args →
        tm' = .TailCallDirect callee { slice := s1 } →
        DirectCallCompat beforeEntry afterEntry args.val s1.val ftS ftT) →
      TermContinuations runtime source target before after baseBefore baseAfter
        beforeEntry afterEntry blk.term ftS ftT related s t →
      WholeFunctionSite runtime source target edit hsole related s t
  | external :
      StrictMatchStep (step runtime source) related s (step runtime target t) →
      WholeFunctionSite runtime source target edit hsole related s t

/-- Every classified `WholeFunctionSite` discharges `Site` constructively via
`Site.inserted` / `Site.failed` / `Site.removed` / `Site.hoistedJump_of_soleUse` /
`Site.retained_of_soleUse_prim` / `Site.retained_of_soleUse_controlInstr` /
`Site.retained_of_soleUse_term`. -/
theorem WholeFunctionSite.toSite {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    {hsole : SoleUseAtStart before h edit.index edit.parameter}
    {related : State World → State World → Prop} {s t : State World}
    (site : WholeFunctionSite runtime source target edit hsole related s t) :
    Site runtime source target edit related s t := by
  cases site with
  | inserted row hread hst hrel _ => exact Site.inserted row hread hst hrel
  | failed old row hseg hreadS hreadT hrej hheap hrel =>
    exact Site.failed old row hseg hreadS hreadT hrej hheap hrel
  | removed row hread hst hmatch => exact Site.removed row hread hst hmatch
  | headerPrefixLine hsrcCode htgtCode hnext =>
    exact Site.retained (Site.headerPrefixLine_of_discard hsrcCode htgtCode hnext).toMatchStep
  | headerPrefixRedsCheck hsrcCode htgtCode hnext =>
    exact Site.retained (Site.headerPrefixRedsCheck hsrcCode htgtCode hnext).toMatchStep
  | hoistedJump hblk hterm huses hlenRew hotherRew hpidxLt horigAt horigRead hsubst hprojS hprojT
      hsrcCode htgtCode hhdrS hhdrT hparamsEq hvals hexempt hjumpRel =>
    exact Site.retained (Site.hoistedJump_of_soleUse hsole hblk hterm huses hlenRew hotherRew hpidxLt horigAt
      horigRead hsubst hprojS hprojT hsrcCode htgtCode hhdrS hhdrT hparamsEq hvals hexempt hjumpRel).toMatchStep
  | retainedPrim hblk hins hne huses hsubst hvt hlit hprojS hprojT hop hsrcCode htgtCode
      hmod hproc hvals hexempt hdsts hnextRel hfailRel =>
    exact Site.retained (Site.retained_of_soleUse_prim hsole hblk hins hne huses hsubst hvt hlit hprojS hprojT
      hsrcCode htgtCode hop hproc hmod hvals hexempt hdsts hnextRel hfailRel).toMatchStep
  | retainedControlInstr hblk hins hne huses hsubst hprojS hprojT hsrcCode htgtCode hvals hexempt
      hdirect hcont =>
    exact Site.retained (Site.retained_of_soleUse_controlInstr hsole hblk hins hne huses hsubst hprojS hprojT
      hsrcCode htgtCode hvals hexempt hdirect hcont).toMatchStep
  | retainedTerm hblk huses hsubst hprojS hprojT hsrcCode htgtCode hvals hexempt hparam0 hblkParams
      hdirect hcont =>
    exact Site.retained (Site.retained_of_soleUse_term hsole hblk huses hsubst hprojS hprojT hsrcCode htgtCode
      hvals hexempt hparam0 hblkParams hdirect hcont).toMatchStep
  | external hmatch => exact Site.retained hmatch.toMatchStep

/-- **Constructive Step-Progress Dichotomy for `WholeFunctionSite` (closes Carbon #497 P2-1):**
Every continuing target step `step runtime target t = .next output t'` EITHER matches `≥ 1`
source step (`step runtime source s = .next first mid` + `Steps mid rest next` with matching
`eraseInternalEvents`) OR is `WholeFunctionSite.inserted` (stuttering `n = 0`, `output = []`,
leaving `InsertedAt` so the 2-valued rank `if ∃ r : InsertedAt target t edit, True then 1 else 0`
strictly decreases `1 → 0`). -/
theorem WholeFunctionSite.stepProgress {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    {hsole : SoleUseAtStart before h edit.index edit.parameter}
    {related : State World → State World → Prop} {s t : State World}
    (site : WholeFunctionSite runtime source target edit hsole related s t)
    {output : Trace} {t' : State World}
    (ht : step runtime target t = .next output t') :
    (∃ first mid rest next,
      step runtime source s = .next first mid ∧
      Steps (step runtime source) mid rest next ∧
      eraseInternalEvents (first ++ rest) = eraseInternalEvents output ∧
      related next t') ∨
    (output = [] ∧ related s t' ∧
      Nonempty (InsertedAt target t edit) ∧
      ¬ Nonempty (InsertedAt target t' edit)) := by
  have ofStrict : StrictMatchStep (step runtime source) related s (step runtime target t) →
      (∃ first mid rest next,
        step runtime source s = .next first mid ∧
        Steps (step runtime source) mid rest next ∧
        eraseInternalEvents (first ++ rest) = eraseInternalEvents output ∧
        related next t') ∨
      (output = [] ∧ related s t' ∧
        Nonempty (InsertedAt target t edit) ∧
        ¬ Nonempty (InsertedAt target t' edit)) := fun hs => by
    rw [ht] at hs; exact Or.inl hs
  cases site with
  | inserted row hread hst hrel hnotIns =>
    have hT := start_success (runtime := runtime) row.start.code hread hst
    rw [hT, TracedStep.next.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    exact Or.inr ⟨rfl, hrel, ⟨row⟩, hnotIns⟩
  | @failed atHeader costs _ old row prefixRun sourceRead targetRead rejects sameHeap joined =>
    have hLate := start_failure (runtime := runtime) old.code sourceRead
      (rejects_start (runtime := runtime) rejects)
    have hEarly := start_failure (runtime := runtime) row.start.code targetRead
      (rejects_start (runtime := runtime) (rejects.same_heap sameHeap))
    rw [hEarly.step_eq, TracedStep.next.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    have hchargeNil : ∀ (slice budget cost : Nat), eraseInternalEvents (Spec.charge slice budget cost).1 = [] := by
      intro slice budget cost
      unfold Spec.charge
      split <;> simp [eraseInternalEvents, yieldTrace]
    have hpre := prefixRun.execution.1
    have hpreObs : eraseInternalEvents (LiftCfgSimulation.chargePath runtime.sliceReds s.process.reds costs).1 = [] :=
      UnrollSimulation.erase_charges _ _ _
    generalize (LiftCfgSimulation.chargePath runtime.sliceReds s.process.reds costs).1 = preTr at hpre hpreObs
    cases hpre with
    | refl =>
      refine Or.inl ⟨_, _, [], _, hLate.step_eq, .refl _, ?_, joined⟩
      simp only [List.append_nil, hchargeNil]
    | next hfirst hrest =>
      have h1 := Steps.next hLate.step_eq (.refl _)
      rw [List.append_nil] at h1
      refine Or.inl ⟨_, _, _, _, hfirst, hrest.append h1, ?_, joined⟩
      rw [← List.append_assoc, eraseInternalEvents_append, hpreObs, List.nil_append, hchargeNil, hchargeNil]
  | removed row hread hst hmatch =>
    have hS := start_success (runtime := runtime) row.code hread hst
    rw [ht] at hmatch
    obtain ⟨actual, nextS, hsteps, hobs, hrel⟩ := hmatch
    exact Or.inl ⟨[], _, actual, nextS, hS, hsteps, by simpa only [List.nil_append] using hobs, hrel⟩
  | headerPrefixLine hsrcCode htgtCode hnext =>
    exact ofStrict (Site.headerPrefixLine_of_discard hsrcCode htgtCode hnext)
  | headerPrefixRedsCheck hsrcCode htgtCode hnext =>
    exact ofStrict (Site.headerPrefixRedsCheck hsrcCode htgtCode hnext)
  | hoistedJump hblk hterm huses hlenRew hotherRew hpidxLt horigAt horigRead hsubst hprojS hprojT
      hsrcCode htgtCode hhdrS hhdrT hparamsEq hvals hexempt hjumpRel =>
    exact ofStrict (Site.hoistedJump_of_soleUse hsole hblk hterm huses hlenRew hotherRew hpidxLt horigAt
      horigRead hsubst hprojS hprojT hsrcCode htgtCode hhdrS hhdrT hparamsEq hvals hexempt hjumpRel)
  | retainedPrim hblk hins hne huses hsubst hvt hlit hprojS hprojT hop hsrcCode htgtCode
      hmod hproc hvals hexempt hdsts hnextRel hfailRel =>
    exact ofStrict (Site.retained_of_soleUse_prim hsole hblk hins hne huses hsubst hvt hlit hprojS hprojT
      hsrcCode htgtCode hop hproc hmod hvals hexempt hdsts hnextRel hfailRel)
  | retainedControlInstr hblk hins hne huses hsubst hprojS hprojT hsrcCode htgtCode hvals hexempt
      hdirect hcont =>
    exact ofStrict (Site.retained_of_soleUse_controlInstr hsole hblk hins hne huses hsubst hprojS hprojT
      hsrcCode htgtCode hvals hexempt hdirect hcont)
  | retainedTerm hblk huses hsubst hprojS hprojT hsrcCode htgtCode hvals hexempt hparam0 hblkParams
      hdirect hcont =>
    exact ofStrict (Site.retained_of_soleUse_term hsole hblk huses hsubst hprojS hprojT hsrcCode htgtCode
      hvals hexempt hparam0 hblkParams hdirect hcont)
  | external hmatch =>
    exact ofStrict hmatch

/-- Whole-function multi-step trace refinement certificate for a single `Hoist` edit with
`SoleUseAtStart`: replaces opaque `Site.retained` proofs on `before` with structured
`WholeFunctionSite` classification. -/
structure WholeFunctionLink (runtime : Runtime World) (source target : Program) (s₀ t₀ : State World)
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    (hsole : SoleUseAtStart before h edit.index edit.parameter) where
  sourceCore : ssa.SsaProgram
  targetCore : ssa.SsaProgram
  sourceFunction : sourceCore.functions.val[fi.val]? = some before
  targetFunction : targetCore.functions.val[fi.val]? = some after
  external : Exports
  sourceProjection : CoreToFullSsa.program (funIndex := none) sourceCore external = some source
  targetProjection : CoreToFullSsa.program (funIndex := none) targetCore external = some target
  related : State World → State World → Prop
  entry : related s₀ t₀
  classify : ∀ s t, PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t →
    related s t → WholeFunctionSite runtime source target edit hsole related s t

def WholeFunctionLink.toLinked {runtime : Runtime World} {source target : Program} {s₀ t₀ : State World}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    {hsole : SoleUseAtStart before h edit.index edit.parameter}
    (wf : WholeFunctionLink runtime source target s₀ t₀ edit hsole) :
    Linked runtime source target s₀ t₀ edit where
  sourceCore := wf.sourceCore
  targetCore := wf.targetCore
  sourceFunction := wf.sourceFunction
  targetFunction := wf.targetFunction
  external := wf.external
  sourceProjection := wf.sourceProjection
  targetProjection := wf.targetProjection
  related := wf.related
  entry := wf.entry
  sites := fun s t reached rel => (wf.classify s t reached rel).toSite

/-- **Whole-Function Single-Edit Multi-Step Trace Refinement:**
Assembles `WholeFunctionLink` into full multi-step observable trace refinement + final-run
preservation `Refines runtime source target s₀ t₀`. -/
theorem WholeFunctionLink.refines {runtime : Runtime World} {source target : Program} {s₀ t₀ : State World}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    {hsole : SoleUseAtStart before h edit.index edit.parameter}
    (wf : WholeFunctionLink runtime source target s₀ t₀ edit hsole) :
    Refines runtime source target s₀ t₀ :=
  wf.toLinked.refines

/-- **End-to-end Semantic Refinement for PR #410 `BsmExt.opt.bsm.hoist_starts`**:
Composes semantic links across the real extracted PR #410 `BsmExt.opt.bsm.hoist_starts`
(which calls `BsmExt.opt.bsm.hoist_one`), handing every accepted header rewrite its full
`Hoist` certificate together with `SoleUseAtStart` (discharging `Site.retained` via
`Site.retained_of_soleUse_prim` and the unified `Site.retained_of_soleUse_term` dispatcher
covering 100% of `CoreToFullSsa.term` projections) and `HasContextEdge`. -/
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

/-- **End-to-End Whole-Function Multi-Step Trace Refinement for PR #410 `BsmExt.opt.bsm.hoist_starts`**:
Composes `WholeFunctionLink` (which constructively discharges every plain-predecessor rewritten edge
via `Site.hoistedJump_of_soleUse`, every retained primitive instruction via
`Site.retained_of_soleUse_prim`, every retained non-tail `.control` instruction via
`Site.retained_of_soleUse_controlInstr`, and every retained terminator via
`Site.retained_of_soleUse_term`) across all header rewrites performed by `BsmExt.opt.bsm.hoist_starts`. -/
theorem semantic_refinement_ext_wholeFunction (runtime : Runtime World) {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi : Usize} {n : U32}
    (run : BsmExt.opt.bsm.hoist_starts before facts fi = ok (n, after, next))
    (program : ssa.SsaFunction → Program) (entry : ssa.SsaFunction → State World)
    (link : ∀ {f g fx gx h} (edit : Hoist f g fx gx fi h)
      (hsole : SoleUseAtStart f h edit.index edit.parameter),
      HasContextEdge f edit.position edit.marks edit.incoming →
      Nonempty (WholeFunctionLink runtime (program f) (program g) (entry f) (entry g) edit hsole)) :
    Refines runtime (program before) (program after) (entry before) (entry after) :=
  semantic_refinement_ext runtime run program entry fun edit hsole hctx =>
    let ⟨wf⟩ := link edit hsole hctx
    ⟨wf.toLinked⟩

/-! ### Phase-Invariant Transitions (`HoistRel`) & `CoreToFullSsa.codeAt` Layout Alignment -/

/-- Exemption predicate for normal execution (outside the header prefix `0 ≤ k < edit.index`):
exempts ONLY `edit.parameter` and target-only fresh values `id.val ≥ before.val_types.val.length`
(such as `nm = emitted.fresh` written by `Site.inserted`). -/
def HoistExemptMain (before : ssa.SsaFunction) {after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h) (id : ssa.ValId) : Prop :=
  id = edit.parameter ∨ before.val_types.val.length ≤ id.val

/-- Exemption predicate for the header prefix `0 ≤ k ≤ edit.index` (after `hoistedJump` enters `h`,
before `Site.removed` executes `edit.result := BsStartMatch(edit.parameter, edit.fail)`):
additionally exempts not-yet-defined `edit.result`. -/
def HoistExemptPrefix (before : ssa.SsaFunction) {after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h) (id : ssa.ValId) : Prop :=
  id = edit.parameter ∨ id = edit.result ∨ before.val_types.val.length ≤ id.val

theorem valuesExcept_main_to_prefix {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    {beforeEntry afterEntry : List ssa.ValId} {rS rT : RegFile}
    (hvals : ValuesExcept edit.rest (HoistExemptMain before edit) beforeEntry afterEntry rS rT) :
    ValuesExcept edit.rest (HoistExemptPrefix before edit) beforeEntry afterEntry rS rT := by
  intro id hne
  apply hvals id
  rintro (h1 | h2)
  · exact hne (Or.inl h1)
  · exact hne (Or.inr (Or.inr h2))

/-- **Phase 1 (`main → predHoisted`, `Site.inserted`):**
Executing the hoisted `BsStartMatch` on a plain predecessor `pred` writes fresh `nm`
(`before.val_types.val.length ≤ nm.val`) into `t.frame.regs` without disturbing
`ValuesExcept edit.rest (HoistExemptMain before edit)` — provided no non-exempt source value
aliases `nm` under `edit.rest`. -/
theorem hoistRel_inserted_step {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    {beforeEntry afterEntry : List ssa.ValId} {s t : State World}
    {nm : ssa.ValId} {addr : Nat} {proc : Process World}
    (hvals : ValuesExcept edit.rest (HoistExemptMain before edit) beforeEntry afterEntry s.frame.regs t.frame.regs)
    (hfresh : ∀ id, ¬ HoistExemptMain before edit id → edit.rest.val[id.val]?.getD id ≠ nm) :
    ValuesExcept edit.rest (HoistExemptMain before edit) beforeEntry afterEntry
      s.frame.regs (startState t (CoreToFullSsa.slot afterEntry nm) addr proc).frame.regs ∧
    (CoreToFullSsa.operand afterEntry nm).read
      (startState t (CoreToFullSsa.slot afterEntry nm) addr proc).frame.regs =
      some (.matchCtx addr) := by
  refine ⟨?_, ?_⟩
  · simpa [startState, State.withRegs, State.advance] using
      hvals.write_target_exempt hfresh (.matchCtx addr)
  · simp [startState, State.withRegs, State.advance, CoreToFullSsa.operand, Operand.read, RegFile.write]

private theorem foldl_write_preserve_except {table : Slice ssa.ValId} {exempt : ssa.ValId → Prop}
    {beforeEntry afterEntry : List ssa.ValId} {rS rT : RegFile}
    (hvals : ValuesExcept table exempt beforeEntry afterEntry rS rT)
    (ps : List ssa.ValId) (vsS vsT : List FullVal)
    (hSameLen : vsS.length = ps.length) (hSameLenT : vsT.length = ps.length)
    (hStep : ∀ j (hj : j < ps.length),
      (exempt (ps[j]'hj) ∨
        (TablePreservesDstExcept table exempt (ps[j]'hj) ∧
          vsS[j]'(hSameLen.symm ▸ hj) = vsT[j]'(hSameLenT.symm ▸ hj))) ∧
      (exempt (ps[j]'hj) →
        (∀ id, ¬ exempt id → id ≠ ps[j]'hj) ∧
        (∀ id, ¬ exempt id → table.val[id.val]?.getD id ≠ ps[j]'hj))) :
    ValuesExcept table exempt beforeEntry afterEntry
      (((ps.map (CoreToFullSsa.slot beforeEntry)).zip vsS).foldl
        (fun regs (slot, v) => regs.write slot v) rS)
      (((ps.map (CoreToFullSsa.slot afterEntry)).zip vsT).foldl
        (fun regs (slot, v) => regs.write slot v) rT) := by
  induction ps generalizing vsS vsT rS rT with
  | nil => exact hvals
  | cons p ps ih =>
    cases vsS with
    | nil => cases hSameLen
    | cons vS vsS =>
      cases vsT with
      | nil => cases hSameLenT
      | cons vT vsT =>
        simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
        have h0 := hStep 0 (Nat.zero_lt_succ ps.length)
        have hnext : ValuesExcept table exempt beforeEntry afterEntry
            (rS.write (CoreToFullSsa.slot beforeEntry p) vS)
            (rT.write (CoreToFullSsa.slot afterEntry p) vT) := by
          rcases h0.1 with hex | ⟨hpres, hveq⟩
          · obtain ⟨hneId, hneTab⟩ := h0.2 hex
            intro id hid
            have hslotB : CoreToFullSsa.slot beforeEntry id ≠ CoreToFullSsa.slot beforeEntry p :=
              fun heq => hneId id hid (CoreToFullSsa.slot_injective beforeEntry heq)
            have hslotA : CoreToFullSsa.slot afterEntry (table.val[id.val]?.getD id) ≠
                CoreToFullSsa.slot afterEntry p :=
              fun heq => hneTab id hid (CoreToFullSsa.slot_injective afterEntry heq)
            simpa only [CoreToFullSsa.operand, Operand.read, RegFile.write, hslotB, hslotA,
              hslotB.symm, hslotA.symm, ↓reduceIte] using hvals id hid
          · subst hveq
            exact hvals.write hpres vS
        exact ih hnext vsS vsT (Nat.succ.inj hSameLen) (Nat.succ.inj hSameLenT)
          (fun j hj => hStep (j + 1) (Nat.succ_lt_succ hj))

private theorem foldl_write_get_unique {entry : List ssa.ValId} {regs : RegFile}
    {ps : List ssa.ValId} {vs : List FullVal} {p : ssa.ValId} {v : FullVal}
    {idx : Nat} (hidx : idx < ps.length) (hlen : vs.length = ps.length)
    (hpAt : ps[idx]'hidx = p) (hvAt : vs[idx]'(hlen.symm ▸ hidx) = v)
    (huniq : ∀ j (hj : j < ps.length), idx < j → ps[j]'hj ≠ p) :
    (CoreToFullSsa.operand entry p).read
      (((ps.map (CoreToFullSsa.slot entry)).zip vs).foldl
        (fun r (slot, val) => r.write slot val) regs) = some v := by
  induction ps generalizing vs regs idx with
  | nil => cases hidx
  | cons q ps ih =>
    cases vs with
    | nil => cases hlen
    | cons w vs =>
      simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
      cases idx with
      | zero =>
        have hqp : q = p := hpAt
        have hwv : w = v := hvAt
        subst hqp; subst hwv
        have hnotIn : ∀ j (hj : j < ps.length), ps[j]'hj ≠ q := fun j hj =>
          huniq (j + 1) (Nat.succ_lt_succ hj) (Nat.zero_lt_succ j)
        have hpres : ∀ (rs : List ssa.ValId) (ws : List FullVal) (r : RegFile),
            (∀ j (hj : j < rs.length), rs[j]'hj ≠ q) →
            (CoreToFullSsa.operand entry q).read
              (((rs.map (CoreToFullSsa.slot entry)).zip ws).foldl
                (fun r (slot, val) => r.write slot val) r) =
            (CoreToFullSsa.operand entry q).read r := by
          intro rs
          induction rs with
          | nil => intro _ _ _; rfl
          | cons x xs ihx =>
            intro ws r hne
            cases ws with
            | nil => rfl
            | cons y ys =>
              simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
              rw [ihx ys _ (fun j hj => hne (j + 1) (Nat.succ_lt_succ hj))]
              have hxq : x ≠ q := hne 0 (Nat.zero_lt_succ xs.length)
              have hslot : CoreToFullSsa.slot entry q ≠ CoreToFullSsa.slot entry x :=
                fun heq => hxq (CoreToFullSsa.slot_injective entry heq).symm
              simp only [CoreToFullSsa.operand, Operand.read, RegFile.write, hslot.symm, ↓reduceIte]
        rw [hpres ps vs _ hnotIn]
        simp only [CoreToFullSsa.operand, Operand.read, RegFile.write, ↓reduceIte]
      | succ k =>
        exact ih (Nat.lt_of_succ_lt_succ hidx) (Nat.succ.inj hlen) hpAt hvAt
          (fun j hj hlt => huniq (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hlt))

/-- **Phase 2 (`predHoisted → headerPrefix 0`, `Site.hoistedJump_of_soleUse`):**
Crossing a plain predecessor's rewritten `Jump h` edge establishes the header-prefix invariant
at `(h, 0)`:
1. `ValuesExcept edit.rest (HoistExemptPrefix before edit)` holds on the updated registers;
2. `edit.parameter` holds `origVal` in source and `valsT[edit.position]` (the hoisted cursor)
   in target! -/
theorem hoistRel_hoistedJump_to_headerPrefix {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    {beforeEntry afterEntry : List ssa.ValId} {rS rT : RegFile}
    {hdrBlk : ssa.SsaBlock} {valsT : List FullVal} {origVal : FullVal}
    (hvals : ValuesExcept edit.rest (HoistExemptMain before edit) beforeEntry afterEntry rS rT)
    (hlen : valsT.length = hdrBlk.params.val.length)
    (hpidx : edit.position.val < hdrBlk.params.val.length)
    (hparamAt : hdrBlk.params.val[edit.position.val]'hpidx = edit.parameter)
    (hparamLast : ∀ j (hj : j < hdrBlk.params.val.length), edit.position.val < j →
      hdrBlk.params.val[j]'hj ≠ edit.parameter)
    (hotherPres : ∀ j (hj : j < hdrBlk.params.val.length), j ≠ edit.position.val →
      hdrBlk.params.val[j]'hj ≠ edit.parameter →
      TablePreservesDstExcept edit.rest (HoistExemptPrefix before edit) (hdrBlk.params.val[j]'hj))
    (hparamNotAliased : ∀ id, ¬ HoistExemptPrefix before edit id →
      edit.rest.val[id.val]?.getD id ≠ edit.parameter) :
    let rS' := ((hdrBlk.params.val.map (CoreToFullSsa.slot beforeEntry)).zip
      (valsT.set edit.position.val origVal)).foldl (fun regs (slot, v) => regs.write slot v) rS
    let rT' := ((hdrBlk.params.val.map (CoreToFullSsa.slot afterEntry)).zip valsT).foldl
      (fun regs (slot, v) => regs.write slot v) rT
    ValuesExcept edit.rest (HoistExemptPrefix before edit) beforeEntry afterEntry rS' rT' ∧
    (CoreToFullSsa.operand beforeEntry edit.parameter).read rS' = some origVal ∧
    (CoreToFullSsa.operand afterEntry edit.parameter).read rT' =
      some (valsT[edit.position.val]'(hlen.symm ▸ hpidx)) := by
  have hvalsPref := valuesExcept_main_to_prefix hvals
  have hsetLen : (valsT.set edit.position.val origVal).length = hdrBlk.params.val.length := by
    rw [List.length_set, hlen]
  refine ⟨?_, ?_, ?_⟩
  · refine foldl_write_preserve_except hvalsPref hdrBlk.params.val
      (valsT.set edit.position.val origVal) valsT hsetLen hlen (fun j hj => ?_)
    refine ⟨?_, ?_⟩
    · by_cases hjp : hdrBlk.params.val[j]'hj = edit.parameter
      · exact Or.inl (Or.inl hjp)
      · have hjNe : j ≠ edit.position.val := fun heq => by subst heq; exact hjp hparamAt
        refine Or.inr ⟨hotherPres j hj hjNe hjp, ?_⟩
        rw [List.getElem_set_ne (Ne.symm hjNe)]
    · intro hex
      by_cases hjp : hdrBlk.params.val[j]'hj = edit.parameter
      · rw [hjp]
        exact ⟨fun id hid heq => hid (Or.inl heq), hparamNotAliased⟩
      · have hjNe : j ≠ edit.position.val := fun heq => by subst heq; exact hjp hparamAt
        have hpr := hotherPres j hj hjNe hjp
        exact ⟨fun id hid heq => hid (heq ▸ hex), fun id hid => hpr.2 id hid (fun heq => hid (heq ▸ hex))⟩
  · refine foldl_write_get_unique hpidx hsetLen hparamAt ?_ hparamLast
    rw [List.getElem_set_self]
  · exact foldl_write_get_unique hpidx hlen hparamAt rfl hparamLast

/-- **Phase 2b (`main → headerPrefix 0`, `HasContextEdge` back-edge / context predecessor):**
Direct corollary of `hoistRel_hoistedJump_to_headerPrefix` when a context edge (e.g., a loop
back-edge) jumps back to header `h` passing the SAME existing cursor `valsT[edit.position]` on
both `before` and `after` (`origVal = valsT[edit.position]`). -/
theorem hoistRel_contextEdge_to_headerPrefix {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    {beforeEntry afterEntry : List ssa.ValId} {rS rT : RegFile}
    {hdrBlk : ssa.SsaBlock} {valsT : List FullVal}
    (hvals : ValuesExcept edit.rest (HoistExemptMain before edit) beforeEntry afterEntry rS rT)
    (hlen : valsT.length = hdrBlk.params.val.length)
    (hpidx : edit.position.val < hdrBlk.params.val.length)
    (hparamAt : hdrBlk.params.val[edit.position.val]'hpidx = edit.parameter)
    (hparamLast : ∀ j (hj : j < hdrBlk.params.val.length), edit.position.val < j →
      hdrBlk.params.val[j]'hj ≠ edit.parameter)
    (hotherPres : ∀ j (hj : j < hdrBlk.params.val.length), j ≠ edit.position.val →
      hdrBlk.params.val[j]'hj ≠ edit.parameter →
      TablePreservesDstExcept edit.rest (HoistExemptPrefix before edit) (hdrBlk.params.val[j]'hj))
    (hparamNotAliased : ∀ id, ¬ HoistExemptPrefix before edit id →
      edit.rest.val[id.val]?.getD id ≠ edit.parameter) :
    let rS' := ((hdrBlk.params.val.map (CoreToFullSsa.slot beforeEntry)).zip valsT).foldl
      (fun regs (slot, v) => regs.write slot v) rS
    let rT' := ((hdrBlk.params.val.map (CoreToFullSsa.slot afterEntry)).zip valsT).foldl
      (fun regs (slot, v) => regs.write slot v) rT
    ValuesExcept edit.rest (HoistExemptPrefix before edit) beforeEntry afterEntry rS' rT' ∧
    (CoreToFullSsa.operand beforeEntry edit.parameter).read rS' =
      some (valsT[edit.position.val]'(hlen.symm ▸ hpidx)) ∧
    (CoreToFullSsa.operand afterEntry edit.parameter).read rT' =
      some (valsT[edit.position.val]'(hlen.symm ▸ hpidx)) := by
  have h := hoistRel_hoistedJump_to_headerPrefix edit hvals hlen hpidx hparamAt hparamLast
    hotherPres hparamNotAliased (origVal := valsT[edit.position.val]'(hlen.symm ▸ hpidx))
  simpa only [List.set_getElem_self] using h

/-- **Phase 3 (`headerPrefix k → headerPrefix (k + 1)` for `k < edit.index`):**
Any retained instruction in the header prefix `0 ≤ k < edit.index` whose destinations exclude
`edit.parameter` and satisfy `TablePreservesDstExcept edit.rest (HoistExemptPrefix before edit)`
preserves BOTH `ValuesExcept edit.rest (HoistExemptPrefix before edit)` AND the bitstring/cursor
values held in `edit.parameter` on source and target! -/
theorem hoistRel_headerPrefix_step {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    {beforeEntry afterEntry : List ssa.ValId} {rS rT : RegFile}
    {origVal ctxVal : FullVal} {dsts : List ssa.ValId} {vals : List FullVal}
    (hvals : ValuesExcept edit.rest (HoistExemptPrefix before edit) beforeEntry afterEntry rS rT)
    (hparamS : (CoreToFullSsa.operand beforeEntry edit.parameter).read rS = some origVal)
    (hparamT : (CoreToFullSsa.operand afterEntry edit.parameter).read rT = some ctxVal)
    (hnoParam : edit.parameter ∉ dsts)
    (hpres : ∀ d ∈ dsts, TablePreservesDstExcept edit.rest (HoistExemptPrefix before edit) d) :
    let rS' := ((dsts.map (CoreToFullSsa.slot beforeEntry)).zip vals).foldl
      (fun regs (slot, v) => regs.write slot v) rS
    let rT' := ((dsts.map (CoreToFullSsa.slot afterEntry)).zip vals).foldl
      (fun regs (slot, v) => regs.write slot v) rT
    ValuesExcept edit.rest (HoistExemptPrefix before edit) beforeEntry afterEntry rS' rT' ∧
    (CoreToFullSsa.operand beforeEntry edit.parameter).read rS' = some origVal ∧
    (CoreToFullSsa.operand afterEntry edit.parameter).read rT' = some ctxVal := by
  have keepParam : ∀ (entry : List ssa.ValId) (r : RegFile) (ds : List ssa.ValId) (vs : List FullVal),
      edit.parameter ∉ ds →
      (CoreToFullSsa.operand entry edit.parameter).read
        (((ds.map (CoreToFullSsa.slot entry)).zip vs).foldl (fun acc (slot, v) => acc.write slot v) r) =
      (CoreToFullSsa.operand entry edit.parameter).read r := by
    intro entry r ds vs hnm
    induction ds generalizing r vs with
    | nil => rfl
    | cons d ds ih =>
      cases vs with
      | nil => rfl
      | cons v vs =>
        simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
        rw [ih _ vs (fun hm => hnm (List.mem_cons_of_mem _ hm))]
        have hne : edit.parameter ≠ d := fun heq => hnm (heq ▸ List.mem_cons_self ..)
        have hslot : CoreToFullSsa.slot entry edit.parameter ≠ CoreToFullSsa.slot entry d :=
          fun heq => hne (CoreToFullSsa.slot_injective entry heq)
        simp only [CoreToFullSsa.operand, Operand.read, RegFile.write, hslot.symm, ↓reduceIte]
  exact ⟨hvals.foldl_write dsts vals hpres,
    (keepParam beforeEntry rS dsts vals hnoParam).trans hparamS,
    (keepParam afterEntry rT dsts vals hnoParam).trans hparamT⟩

/-- **Phase 4 (`headerPrefix edit.index → main`, `Site.removed`):**
When `Site.removed` executes the removed `edit.result := BsStartMatch(edit.parameter, edit.fail)`
on source (writing `.matchCtx addr` into `edit.result` while target already holds `.matchCtx addr`
in `edit.parameter = edit.rest[edit.result]`), **`edit.result` is brought back into agreement**
and the full `ValuesExcept edit.rest (HoistExemptMain before edit)` invariant is restored! -/
theorem hoistRel_removed_to_main {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    {beforeEntry afterEntry : List ssa.ValId} {s t : State World}
    {addr : Nat} {proc : Process World}
    (hvals : ValuesExcept edit.rest (HoistExemptPrefix before edit) beforeEntry afterEntry s.frame.regs t.frame.regs)
    (hparamT : (CoreToFullSsa.operand afterEntry edit.parameter).read t.frame.regs = some (.matchCtx addr))
    (hmapRes : edit.rest.val[edit.result.val]?.getD edit.result = edit.parameter) :
    ValuesExcept edit.rest (HoistExemptMain before edit) beforeEntry afterEntry
      (startState s (CoreToFullSsa.slot beforeEntry edit.result) addr proc).frame.regs
      t.frame.regs := by
  intro id hnotMain
  by_cases hidRes : id = edit.result
  · subst hidRes
    simp only [startState, State.withRegs, State.advance, CoreToFullSsa.operand, Operand.read,
      RegFile.write, ↓reduceIte, hmapRes]
    exact hparamT.symm
  · have hnotPref : ¬ HoistExemptPrefix before edit id := by
      rintro (h1 | h2 | h3)
      · exact hnotMain (Or.inl h1)
      · exact hidRes h2
      · exact hnotMain (Or.inr h3)
    have hslot : CoreToFullSsa.slot beforeEntry id ≠ CoreToFullSsa.slot beforeEntry edit.result :=
      fun heq => hidRes (CoreToFullSsa.slot_injective beforeEntry heq)
    simpa only [startState, State.withRegs, State.advance, CoreToFullSsa.operand, Operand.read,
      RegFile.write, hslot, hslot.symm, ↓reduceIte] using hvals id hnotPref

/-- **Phase 5 (`main → main`):**
Any retained instruction or normal jump edge in `main` writing destinations satisfying
`TablePreservesDstExcept edit.rest (HoistExemptMain before edit)` preserves
`ValuesExcept edit.rest (HoistExemptMain before edit)`. -/
theorem hoistRel_main_write_step {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    {beforeEntry afterEntry : List ssa.ValId} {rS rT : RegFile}
    {dsts : List ssa.ValId} {vals : List FullVal}
    (hvals : ValuesExcept edit.rest (HoistExemptMain before edit) beforeEntry afterEntry rS rT)
    (hpres : ∀ d ∈ dsts, TablePreservesDstExcept edit.rest (HoistExemptMain before edit) d) :
    ValuesExcept edit.rest (HoistExemptMain before edit) beforeEntry afterEntry
      (((dsts.map (CoreToFullSsa.slot beforeEntry)).zip vals).foldl
        (fun regs (slot, v) => regs.write slot v) rS)
      (((dsts.map (CoreToFullSsa.slot afterEntry)).zip vals).foldl
        (fun regs (slot, v) => regs.write slot v) rT) :=
  hvals.foldl_write dsts vals hpres

private theorem filter_zipIdx_ne_eq {α : Type _} (l : List α) (idx : Nat) :
    (l.zipIdx.filter (fun p => p.2 != idx)).map Prod.fst = l.eraseIdx idx := by
  have aux : ∀ (xs : List α) (off : Nat),
      ((xs.zipIdx off).filter (fun p => p.2 != off + idx)).map Prod.fst = xs.eraseIdx idx := by
    intro xs
    induction xs generalizing idx with
    | nil => intro _; simp [List.zipIdx, List.eraseIdx]
    | cons x xs ih =>
      intro off
      cases idx with
      | zero =>
        simp only [List.zipIdx_cons, List.filter_cons, Nat.add_zero, bne_self_eq_false,
          Bool.false_eq_true, ↓reduceIte, List.eraseIdx_zero]
        have hno : ∀ (ys : List α) (n : Nat), off < n →
            ((ys.zipIdx n).filter (fun p => p.2 != off)).map Prod.fst = ys := by
          intro ys
          induction ys with
          | nil => intro _ _; rfl
          | cons y ys ihy =>
            intro n hn
            have hne : (n != off) = true := by simp; omega
            simp only [List.zipIdx_cons, List.filter_cons, hne, ↓reduceIte, List.map_cons]
            exact congrArg (y :: ·) (ihy (n + 1) (by omega))
        exact hno xs (off + 1) (Nat.lt_succ_self off)
      | succ k =>
        have hne : (off != off + (k + 1)) = true := by simp
        simp only [List.zipIdx_cons, List.filter_cons, hne, ↓reduceIte, List.map_cons,
          List.eraseIdx_cons_succ]
        have hstep : off + (k + 1) = (off + 1) + k := by omega
        rw [hstep]
        exact congrArg (x :: ·) (ih k (off + 1))
  simpa using aux l 0

/-- **Header Row Index Alignment (`k < edit.index`, directly from `edit.removed`):**
For every instruction row `k < edit.index.val` in the header block `h`, `edit.trimmed[k]`
equals `edit.insertedHeader.instrs[k]`. -/
theorem hoist_trimmed_getElem_lt {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    {k : Nat} (hk : k < edit.index.val) :
    edit.trimmed.val[k]? = edit.insertedHeader.instrs.val[k]? := by
  rw [edit.removed, filter_zipIdx_ne_eq, List.getElem?_eraseIdx_of_lt hk]

/-- **Header Row Index Alignment (`edit.index ≤ k`, directly from `edit.removed`):**
For every instruction row `k ≥ edit.index.val` in `edit.trimmed`, `edit.trimmed[k]`
equals `edit.insertedHeader.instrs[k + 1]` (shifted by -1 after removing `edit.index`). -/
theorem hoist_trimmed_getElem_ge {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    {k : Nat} (hk : edit.index.val ≤ k) :
    edit.trimmed.val[k]? = edit.insertedHeader.instrs.val[k + 1]? := by
  rw [edit.removed, filter_zipIdx_ne_eq, List.getElem?_eraseIdx_of_ge hk]

private theorem list_mapM_length {α β : Type} (l : List α) (g : α → Option β) (r : List β)
    (hm : l.mapM g = some r) : r.length = l.length := by
  induction l generalizing r with
  | nil => cases Option.some.inj hm; rfl
  | cons x xs ih =>
    simp only [List.mapM_cons] at hm
    obtain ⟨_, _, hm⟩ := option_bind_some_of hm
    obtain ⟨rs, hrs, hm⟩ := option_bind_some_of hm
    cases Option.some.inj hm
    simp [ih rs hrs]

private theorem list_mapM_getElem {α β : Type} (l : List α) (g : α → Option β) (r : List β)
    (i : Nat) (hm : l.mapM g = some r) (hi : i < l.length) (hr : i < r.length) :
    g (l[i]'hi) = some (r[i]'hr) := by
  induction l generalizing r i with
  | nil => cases hi
  | cons x xs ih =>
    simp only [List.mapM_cons] at hm
    obtain ⟨y, hy, hm⟩ := option_bind_some_of hm
    obtain ⟨ys, hys, hm⟩ := option_bind_some_of hm
    cases Option.some.inj hm
    cases i with
    | zero => exact hy
    | succ i' => exact ih ys i' hys (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hr)

private theorem foldl_block_size_shift (l : List ssa.SsaBlock) (n : Nat) :
    l.foldl (fun acc x => acc + x.instrs.val.length + 1) n =
    n + l.foldl (fun acc x => acc + x.instrs.val.length + 1) 0 := by
  induction l generalizing n with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (n + x.instrs.val.length + 1), ih (0 + x.instrs.val.length + 1)]
    omega

private theorem flatten_blocks_getElem {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {localEntry : ssa.FuncId → Option Nat} {link : CoreToFullSsa.Link}
    {bs : List ssa.SsaBlock} {proj : List (List Block)}
    (hmap : bs.mapM (fun b => CoreToFullSsa.block f base entry localEntry b link) = some proj) :
    ∃ (hlen : proj.length = bs.length),
      ∀ (i : Nat) (hi : i < bs.length),
        (proj[i]'(hlen.symm ▸ hi)).length = (bs[i]'hi).instrs.val.length + 1 ∧
        ∀ (off : Nat), off < (proj[i]'(hlen.symm ▸ hi)).length →
          proj.flatten[(bs.take i).foldl (fun acc b => acc + b.instrs.val.length + 1) 0 + off]? =
            (proj[i]'(hlen.symm ▸ hi))[off]? := by
  induction bs generalizing proj with
  | nil =>
    cases Option.some.inj hmap
    exact ⟨rfl, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | cons b bs ih =>
    simp only [List.mapM_cons] at hmap
    obtain ⟨pb, hpb, hmap⟩ := option_bind_some_of hmap
    obtain ⟨pbs, hpbs, hmap⟩ := option_bind_some_of hmap
    cases Option.some.inj hmap
    have hpbLen : pb.length = b.instrs.val.length + 1 := by
      simp only [CoreToFullSsa.block] at hpb
      obtain ⟨body, hbody, hpb⟩ := option_bind_some_of hpb
      obtain ⟨last, _, hpb⟩ := option_bind_some_of hpb
      cases Option.some.inj hpb
      simp [list_mapM_length b.instrs.val _ body hbody]
    obtain ⟨hpbsLen, hrec⟩ := ih hpbs
    refine ⟨by simp [hpbsLen], fun i hi => ?_⟩
    cases i with
    | zero =>
      refine ⟨hpbLen, fun off hoff => ?_⟩
      simp only [List.take_zero, List.foldl_nil, Nat.zero_add, List.flatten_cons, List.getElem_cons_zero] at hoff ⊢
      rw [List.getElem?_append_left hoff]
    | succ i' =>
      have hi' : i' < bs.length := Nat.lt_of_succ_lt_succ hi
      obtain ⟨hlenI, hgetI⟩ := hrec i' hi'
      refine ⟨hlenI, fun off hoff => ?_⟩
      have hfold : ((b :: bs).take (i' + 1)).foldl (fun acc x => acc + x.instrs.val.length + 1) 0 =
          pb.length + (bs.take i').foldl (fun acc x => acc + x.instrs.val.length + 1) 0 := by
        simp only [List.take_succ_cons, List.foldl_cons, Nat.zero_add]
        rw [foldl_block_size_shift (bs.take i') (b.instrs.val.length + 1), hpbLen]
      rw [hfold, Nat.add_assoc, List.flatten_cons, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      exact hgetI off hoff

/-- **`CoreToFullSsa.codeAt` Layout Alignment for Any Projected Instruction:**
If `CoreToFullSsa.function f base localEntry link = some arr` is placed in `program.blocks` at
`base`, then at `pc = CoreToFullSsa.blockPc f base b + k` (`k < blk.instrs.val.length`),
`CoreToFullSsa.codeAt program s` equals `CoreToFullSsa.instr f base entry blk.instrs.val[k] link`! -/
theorem codeAt_instr_of_function {program : Program} {f : ssa.SsaFunction}
    {base : Nat} {localEntry : ssa.FuncId → Option Nat} {link : CoreToFullSsa.Link}
    {arr : Array Block} {entryBlk blk : ssa.SsaBlock} {b k : Nat} {s : State World}
    (hfunc : CoreToFullSsa.function f base localEntry link = some arr)
    (hplaced : ∀ off (hoff : off < arr.size), (program.blocks s.currentModule)[base + off]? = some (arr[off]'hoff))
    (hentry : f.blocks.val.head? = some entryBlk)
    (hblk : f.blocks.val[b]? = some blk)
    (hk : k < blk.instrs.val.length)
    (hpc : s.frame.point.pc = CoreToFullSsa.blockPc f base b + k) :
    CoreToFullSsa.codeAt program s =
      CoreToFullSsa.instr f base entryBlk.params.val (blk.instrs.val[k]'hk) link := by
  simp only [CoreToFullSsa.function, hentry] at hfunc
  obtain ⟨e, he, hfunc⟩ := option_bind_some_of hfunc
  cases Option.some.inj he
  obtain ⟨proj, hmap, hfunc⟩ := option_bind_some_of hfunc
  cases Option.some.inj hfunc
  obtain ⟨hprojLen, hflat⟩ := flatten_blocks_getElem hmap
  have hbLt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
  have hblkEq : f.blocks.val[b]'hbLt = blk :=
    Option.some.inj ((List.getElem?_eq_getElem hbLt).symm.trans hblk)
  obtain ⟨hpbLen, hget⟩ := hflat b hbLt
  have hkLen : k < (proj[b]'(by omega)).length := by rw [hpbLen, hblkEq]; omega
  have hpcEq : CoreToFullSsa.blockPc f base b =
      base + (f.blocks.val.take b).foldl (fun acc x => acc + x.instrs.val.length + 1) 0 :=
    foldl_block_size_shift (f.blocks.val.take b) base
  have hflatGet := hget k hkLen
  have hoffLt : (f.blocks.val.take b).foldl (fun acc x => acc + x.instrs.val.length + 1) 0 + k <
      proj.flatten.length := by
    have hsome : proj.flatten[(f.blocks.val.take b).foldl (fun acc x => acc + x.instrs.val.length + 1) 0 + k]? =
        some ((proj[b]'(by omega))[k]'hkLen) := by
      rw [hflatGet, List.getElem?_eq_getElem hkLen]
    exact (List.getElem?_eq_some_iff.mp hsome).1
  have hcode : CoreToFullSsa.codeAt program s = some ((proj[b]'(by omega))[k]'hkLen) := by
    unfold CoreToFullSsa.codeAt
    rw [hpc, hpcEq, Nat.add_assoc]
    have hp := hplaced _ (by simpa using hoffLt)
    rw [hp]
    have hsome : proj.flatten[(f.blocks.val.take b).foldl (fun acc x => acc + x.instrs.val.length + 1) 0 + k]? =
        some ((proj[b]'(by omega))[k]'hkLen) := by
      rw [hflatGet, List.getElem?_eq_getElem hkLen]
    simpa [List.getElem?_eq_getElem hoffLt] using hsome
  have hmapAt : CoreToFullSsa.block f base entryBlk.params.val localEntry blk link =
      some (proj[b]'(by omega)) := by
    simpa only [hblkEq] using list_mapM_getElem f.blocks.val _ proj b hmap hbLt (by omega)
  simp only [CoreToFullSsa.block] at hmapAt
  obtain ⟨body, hbody, hmapAt⟩ := option_bind_some_of hmapAt
  obtain ⟨last, _, hmapAt⟩ := option_bind_some_of hmapAt
  have hprojBEq : proj[b]'(by omega) = body ++ [.control last] := (Option.some.inj hmapAt).symm
  have hbodyLen : body.length = blk.instrs.val.length := list_mapM_length blk.instrs.val _ body hbody
  have hinsAt : CoreToFullSsa.instr f base entryBlk.params.val (blk.instrs.val[k]'hk) link =
      some (body[k]'(by omega)) :=
    list_mapM_getElem blk.instrs.val _ body k hbody hk (by omega)
  rw [hcode, hinsAt]
  congr 1
  simp only [hprojBEq, List.getElem_append_left (by omega : k < body.length)]

/-- **`CoreToFullSsa.codeAt` Layout Alignment for Any Projected Terminator:**
If `CoreToFullSsa.function f base localEntry link = some arr` is placed in `program.blocks` at
`base`, then at `pc = CoreToFullSsa.blockPc f base b + blk.instrs.val.length`,
`CoreToFullSsa.codeAt program s` equals
`(CoreToFullSsa.term f base entry blk.term link).map Block.control`! -/
theorem codeAt_term_of_function {program : Program} {f : ssa.SsaFunction}
    {base : Nat} {localEntry : ssa.FuncId → Option Nat} {link : CoreToFullSsa.Link}
    {arr : Array Block} {entryBlk blk : ssa.SsaBlock} {b : Nat} {s : State World}
    (hfunc : CoreToFullSsa.function f base localEntry link = some arr)
    (hplaced : ∀ off (hoff : off < arr.size), (program.blocks s.currentModule)[base + off]? = some (arr[off]'hoff))
    (hentry : f.blocks.val.head? = some entryBlk)
    (hblk : f.blocks.val[b]? = some blk)
    (hpc : s.frame.point.pc = CoreToFullSsa.blockPc f base b + blk.instrs.val.length) :
    CoreToFullSsa.codeAt program s =
      (CoreToFullSsa.term f base entryBlk.params.val localEntry blk.term link).map Block.control := by
  simp only [CoreToFullSsa.function, hentry] at hfunc
  obtain ⟨e, he, hfunc⟩ := option_bind_some_of hfunc
  cases Option.some.inj he
  obtain ⟨proj, hmap, hfunc⟩ := option_bind_some_of hfunc
  cases Option.some.inj hfunc
  obtain ⟨hprojLen, hflat⟩ := flatten_blocks_getElem hmap
  have hbLt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
  have hblkEq : f.blocks.val[b]'hbLt = blk :=
    Option.some.inj ((List.getElem?_eq_getElem hbLt).symm.trans hblk)
  obtain ⟨hpbLen, hget⟩ := hflat b hbLt
  have hkLen : blk.instrs.val.length < (proj[b]'(by omega)).length := by rw [hpbLen, hblkEq]; omega
  have hpcEq : CoreToFullSsa.blockPc f base b =
      base + (f.blocks.val.take b).foldl (fun acc x => acc + x.instrs.val.length + 1) 0 :=
    foldl_block_size_shift (f.blocks.val.take b) base
  have hflatGet := hget blk.instrs.val.length hkLen
  have hoffLt : (f.blocks.val.take b).foldl (fun acc x => acc + x.instrs.val.length + 1) 0 +
      blk.instrs.val.length < proj.flatten.length := by
    have hsome : proj.flatten[(f.blocks.val.take b).foldl (fun acc x => acc + x.instrs.val.length + 1) 0 +
        blk.instrs.val.length]? = some ((proj[b]'(by omega))[blk.instrs.val.length]'hkLen) := by
      rw [hflatGet, List.getElem?_eq_getElem hkLen]
    exact (List.getElem?_eq_some_iff.mp hsome).1
  have hcode : CoreToFullSsa.codeAt program s =
      some ((proj[b]'(by omega))[blk.instrs.val.length]'hkLen) := by
    unfold CoreToFullSsa.codeAt
    rw [hpc, hpcEq, Nat.add_assoc]
    have hp := hplaced _ (by simpa using hoffLt)
    rw [hp]
    have hsome : proj.flatten[(f.blocks.val.take b).foldl (fun acc x => acc + x.instrs.val.length + 1) 0 +
        blk.instrs.val.length]? = some ((proj[b]'(by omega))[blk.instrs.val.length]'hkLen) := by
      rw [hflatGet, List.getElem?_eq_getElem hkLen]
    simpa [List.getElem?_eq_getElem hoffLt] using hsome
  have hmapAt : CoreToFullSsa.block f base entryBlk.params.val localEntry blk link =
      some (proj[b]'(by omega)) := by
    simpa only [hblkEq] using list_mapM_getElem f.blocks.val _ proj b hmap hbLt (by omega)
  simp only [CoreToFullSsa.block] at hmapAt
  obtain ⟨body, hbody, hmapAt⟩ := option_bind_some_of hmapAt
  obtain ⟨last, hlast, hmapAt⟩ := option_bind_some_of hmapAt
  have hprojBEq : proj[b]'(by omega) = body ++ [.control last] := (Option.some.inj hmapAt).symm
  have hbodyLen : body.length = blk.instrs.val.length := list_mapM_length blk.instrs.val _ body hbody
  rw [hcode, hlast]
  simp only [Option.map_some]
  congr 1
  simp only [hprojBEq, List.getElem_append_right (Nat.le_of_eq hbodyLen), hbodyLen, Nat.sub_self,
    List.getElem_cons_zero]

/-! ### Full Machine-State Relation (`HoistStateRel`) & Direct `WholeFunctionSite` Discharge -/

/-- Exemption predicate for the `FailureReachable` failure region after `Site.failed`:
`source` crossed `Jump h args` (writing all `edit.block.params.val`) before failing to
`edit.fail`, whereas `target` failed directly from `pred` without entering `h`. By
`Hoist.failure_region`, no block reachable from `edit.fail` without re-entering `h` reads any
`q ∈ edit.block.params.val`, so exempting `edit.block.params.val` preserves soundness across
the entire failure region until return or re-entry into `h`. -/
def HoistExemptFailure (before : ssa.SsaFunction) {after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h) (id : ssa.ValId) : Prop :=
  HoistExemptMain before edit id ∨ id ∈ edit.block.params.val

theorem valuesExcept_main_to_failure {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    {beforeEntry afterEntry : List ssa.ValId} {rS rT : RegFile}
    (hvals : ValuesExcept edit.rest (HoistExemptMain before edit) beforeEntry afterEntry rS rT) :
    ValuesExcept edit.rest (HoistExemptFailure before edit) beforeEntry afterEntry rS rT :=
  fun id hne => hvals id (fun hm => hne (Or.inl hm))

/-- Exemption predicate selected by phase flag `inFail : Bool`:
`false` selects `HoistExemptMain`, `true` selects `HoistExemptFailure`. -/
def HoistExemptBy (before : ssa.SsaFunction) {after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h) (inFail : Bool) (id : ssa.ValId) : Prop :=
  if inFail then HoistExemptFailure before edit id else HoistExemptMain before edit id

theorem hoistRel_inserted_step_exempt {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h) (inFail : Bool)
    {beforeEntry afterEntry : List ssa.ValId} {s t : State World}
    {nm : ssa.ValId} {addr : Nat} {proc : Process World}
    (hvals : ValuesExcept edit.rest (HoistExemptBy before edit inFail) beforeEntry afterEntry s.frame.regs t.frame.regs)
    (hfresh : ∀ id, ¬ HoistExemptBy before edit inFail id → edit.rest.val[id.val]?.getD id ≠ nm) :
    ValuesExcept edit.rest (HoistExemptBy before edit inFail) beforeEntry afterEntry
      s.frame.regs (startState t (CoreToFullSsa.slot afterEntry nm) addr proc).frame.regs ∧
    (CoreToFullSsa.operand afterEntry nm).read
      (startState t (CoreToFullSsa.slot afterEntry nm) addr proc).frame.regs =
      some (.matchCtx addr) := by
  refine ⟨?_, ?_⟩
  · simpa [startState, State.withRegs, State.advance] using
      hvals.write_target_exempt hfresh (.matchCtx addr)
  · simp [startState, State.withRegs, State.advance, CoreToFullSsa.operand, Operand.read, RegFile.write]

private theorem foldl_write_restore_params {table : Slice ssa.ValId} {exempt : ssa.ValId → Prop}
    {beforeEntry afterEntry : List ssa.ValId} {rS rT : RegFile}
    (ps : List ssa.ValId) (vsS vsT : List FullVal)
    (hvals : ValuesExcept table (fun id => exempt id ∨ id ∈ ps) beforeEntry afterEntry rS rT)
    (hSameLen : vsS.length = ps.length) (hSameLenT : vsT.length = ps.length)
    (hStep : ∀ j (hj : j < ps.length),
      (exempt (ps[j]'hj) ∨
        (TablePreservesDstExcept table exempt (ps[j]'hj) ∧
          vsS[j]'(hSameLen.symm ▸ hj) = vsT[j]'(hSameLenT.symm ▸ hj))) ∧
      (exempt (ps[j]'hj) →
        (∀ id, ¬ exempt id → id ≠ ps[j]'hj) ∧
        (∀ id, ¬ exempt id → table.val[id.val]?.getD id ≠ ps[j]'hj))) :
    ValuesExcept table exempt beforeEntry afterEntry
      (((ps.map (CoreToFullSsa.slot beforeEntry)).zip vsS).foldl
        (fun regs (slot, v) => regs.write slot v) rS)
      (((ps.map (CoreToFullSsa.slot afterEntry)).zip vsT).foldl
        (fun regs (slot, v) => regs.write slot v) rT) := by
  induction ps generalizing vsS vsT rS rT with
  | nil =>
    intro id hid
    exact hvals id (by simp [hid])
  | cons p ps ih =>
    cases vsS with
    | nil => cases hSameLen
    | cons vS vsS =>
      cases vsT with
      | nil => cases hSameLenT
      | cons vT vsT =>
        simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
        have h0 := hStep 0 (Nat.zero_lt_succ ps.length)
        have hnext : ValuesExcept table (fun id => exempt id ∨ id ∈ ps) beforeEntry afterEntry
            (rS.write (CoreToFullSsa.slot beforeEntry p) vS)
            (rT.write (CoreToFullSsa.slot afterEntry p) vT) := by
          intro id hid
          have hnotEx : ¬ exempt id := fun h => hid (Or.inl h)
          have hnotPs : id ∉ ps := fun h => hid (Or.inr h)
          rcases h0.1 with hex | ⟨hpres, hveq⟩
          · obtain ⟨hneId, hneTab⟩ := h0.2 hex
            have hneP : id ≠ p := hneId id hnotEx
            have hslotB : CoreToFullSsa.slot beforeEntry id ≠ CoreToFullSsa.slot beforeEntry p :=
              fun heq => hneP (CoreToFullSsa.slot_injective beforeEntry heq)
            have hslotA : CoreToFullSsa.slot afterEntry (table.val[id.val]?.getD id) ≠
                CoreToFullSsa.slot afterEntry p :=
              fun heq => hneTab id hnotEx (CoreToFullSsa.slot_injective afterEntry heq)
            have hnotCons : ¬ (exempt id ∨ id ∈ p :: ps) := by
              rintro (h1 | h2)
              · exact hnotEx h1
              · rcases List.mem_cons.mp h2 with rfl | hm
                · exact hneP rfl
                · exact hnotPs hm
            simpa only [CoreToFullSsa.operand, Operand.read, RegFile.write, hslotB, hslotA,
              hslotB.symm, hslotA.symm, ↓reduceIte] using hvals id hnotCons
          · subst hveq
            by_cases hidP : id = p
            · subst hidP
              have hp1 : table.val[id.val]?.getD id = id := hpres.1
              rw [hp1]
              simp only [CoreToFullSsa.operand, Operand.read, RegFile.write, ↓reduceIte]
              rfl
            · have hneTab : table.val[id.val]?.getD id ≠ p := hpres.2 id hnotEx hidP
              have hslotB : CoreToFullSsa.slot beforeEntry id ≠ CoreToFullSsa.slot beforeEntry p :=
                fun heq => hidP (CoreToFullSsa.slot_injective beforeEntry heq)
              have hslotA : CoreToFullSsa.slot afterEntry (table.val[id.val]?.getD id) ≠
                  CoreToFullSsa.slot afterEntry p :=
                fun heq => hneTab (CoreToFullSsa.slot_injective afterEntry heq)
              have hnotCons : ¬ (exempt id ∨ id ∈ p :: ps) := by
                rintro (h1 | h2)
                · exact hnotEx h1
                · rcases List.mem_cons.mp h2 with rfl | hm
                  · exact hidP rfl
                  · exact hnotPs hm
              simpa only [CoreToFullSsa.operand, Operand.read, RegFile.write, hslotB, hslotA,
                hslotB.symm, hslotA.symm, ↓reduceIte] using hvals id hnotCons
        exact ih vsS vsT hnext (Nat.succ.inj hSameLen) (Nat.succ.inj hSameLenT)
          (fun j hj => hStep (j + 1) (Nat.succ_lt_succ hj))

private theorem sameProcess_charge_left (runtime : Runtime World) (cost : Nat)
    {s : State World} {pT : Process World} (h : SameProcess s.process pT) :
    SameProcess (s.charge runtime cost).2.process pT := by
  simpa [SameProcess, State.charge] using h

private theorem sameProcess_charge_right (runtime : Runtime World) (cost : Nat)
    {pS : Process World} {t : State World} (h : SameProcess pS t.process) :
    SameProcess pS (t.charge runtime cost).2.process := by
  simpa [SameProcess, State.charge] using h

/-- Process-level relation across the `Hoist` execution phases, modulo scheduler reduction budget
(`ProgramSimulation.SameProcess`, ignoring `reds` so `Site.failed` and relocated backward jumps
with differing reduction charges remain related):
- `exact`: `SameProcess pS pT` (normal execution, failure region, context-edge header prefix);
- `cursorPushed slice`: `SameProcess { pS with heap := pS.heap.push ⟨slice, 0⟩ } pT`
  (plain-edge window after `Site.inserted` allocates the cursor early and before `Site.removed`
  catches up on `s.process`). -/
inductive HoistProcessRel : Option BitSlice → Process World → Process World → Prop where
  | exact {pS pT : Process World} : SameProcess pS pT → HoistProcessRel none pS pT
  | cursorPushed (slice : BitSlice) {pS pT : Process World} :
      SameProcess { pS with heap := pS.heap.push ⟨slice, 0⟩ } pT →
      HoistProcessRel (some slice) pS pT

theorem HoistProcessRel.charge_left (runtime : Runtime World) (cost : Nat)
    {pending : Option BitSlice} {s t : State World}
    (h : HoistProcessRel pending s.process t.process) :
    HoistProcessRel pending (s.charge runtime cost).2.process t.process := by
  cases h with
  | exact hs => exact .exact (sameProcess_charge_left runtime cost hs)
  | cursorPushed slice hs =>
    exact .cursorPushed slice (by simpa [SameProcess, State.charge] using hs)

theorem HoistProcessRel.charge_right (runtime : Runtime World) (cost : Nat)
    {pending : Option BitSlice} {s t : State World}
    (h : HoistProcessRel pending s.process t.process) :
    HoistProcessRel pending s.process (t.charge runtime cost).2.process := by
  cases h with
  | exact hs => exact .exact (sameProcess_charge_right runtime cost hs)
  | cursorPushed slice hs =>
    exact .cursorPushed slice (sameProcess_charge_right runtime cost hs)

theorem HoistProcessRel.charge_preserve (runtime : Runtime World) (cost : Nat)
    {pending : Option BitSlice} {s t : State World}
    (h : HoistProcessRel pending s.process t.process) :
    HoistProcessRel pending (s.charge runtime cost).2.process (t.charge runtime cost).2.process :=
  (h.charge_left runtime cost).charge_right runtime cost

/-- `Started` up to scheduler reduction budget (`SameProcess`): `s.process` can execute
`BsStartMatch` on `origVal` to yield `procS'` with `SameProcess procS' t.process`. Invariant
under independent `State.charge` steps on EITHER `s` or `t`. -/
def StartedUpToReds (pS : Process World) (origVal : FullVal) (addr : Nat) (pT : Process World) : Prop :=
  ∃ pS', Started pS origVal addr pS' ∧ SameProcess pS' pT

theorem StartedUpToReds.charge_left (runtime : Runtime World) (cost : Nat)
    {s : State World} {pT : Process World} {origVal : FullVal} {addr : Nat}
    (hst : StartedUpToReds s.process origVal addr pT) :
    StartedUpToReds (s.charge runtime cost).2.process origVal addr pT := by
  obtain ⟨pS', hst', hsame⟩ := hst
  rcases hst' with ⟨slice, rfl, rfl, rfl⟩ | ⟨rfl, hlive, rfl⟩
  · refine ⟨{ (s.charge runtime cost).2.process with
        heap := (s.charge runtime cost).2.process.heap.push ⟨slice, 0⟩ },
      Or.inl ⟨slice, rfl, by simp [State.charge], rfl⟩, ?_⟩
    simpa [SameProcess, State.charge] using hsame
  · refine ⟨(s.charge runtime cost).2.process,
      Or.inr ⟨rfl, by simpa [State.charge] using hlive, rfl⟩, ?_⟩
    exact sameProcess_charge_left runtime cost hsame

theorem StartedUpToReds.charge_right (runtime : Runtime World) (cost : Nat)
    {pS : Process World} {t : State World} {origVal : FullVal} {addr : Nat}
    (hst : StartedUpToReds pS origVal addr t.process) :
    StartedUpToReds pS origVal addr (t.charge runtime cost).2.process := by
  obtain ⟨pS', hst', hsame⟩ := hst
  exact ⟨pS', hst', sameProcess_charge_right runtime cost hsame⟩

theorem StartedUpToReds.charge_preserve (runtime : Runtime World) (cost : Nat)
    {s t : State World} {origVal : FullVal} {addr : Nat}
    (hst : StartedUpToReds s.process origVal addr t.process) :
    StartedUpToReds (s.charge runtime cost).2.process origVal addr (t.charge runtime cost).2.process :=
  (hst.charge_left runtime cost).charge_right runtime cost

/-- Valid `(b, row)` bounds in `before` for a `main` frame (and past `edit.index` when `b = h`). -/
def HoistRowInBounds (before : ssa.SsaFunction) (h index : Usize) (b row : Nat) : Prop :=
  (∃ blk, before.blocks.val[b]? = some blk ∧ row ≤ blk.instrs.val.length) ∧
  (b = h.val → index.val < row)

/-- Exact static plain-predecessor match carried from `Site.inserted` into `HoistStateRel.predHoisted`. -/
def HoistPredHoistedInfo {before after : ssa.SsaFunction} {facts next : opt.facts.Facts}
    {fi h : Usize} (edit : Hoist before after facts next fi h)
    (inFail : Bool) (pred row : Nat) (origArg nm : ssa.ValId) : Prop :=
  (inFail = true → ∀ bU : Usize, bU.val = pred →
    FailureReachable before h (UScalar.cast .Usize edit.fail) bU) ∧
  ∃ blkS blkT,
    before.blocks.val[pred]? = some blkS ∧
    after.blocks.val[pred]? = some blkT ∧
    row = blkS.instrs.val.length ∧
    (∃ args, blkS.term = .Jump (UScalar.cast .U32 h) args ∧
      args.val[edit.position.val]? = some origArg) ∧
    (∃ dsts fargs, blkT.instrs.val[row]? = some (.Prim dsts .BsStartMatch fargs (some edit.fail)) ∧
      dsts.val = [nm])

/-- Per-frame saved continuation relation for non-tail calls (`retainedControlInstr`),
supporting both frames inside the rewritten function `fi` (in `main` or `failureRegion` phase,
with relocated return PCs and `ValuesExcept` registers) and frames in any other function
(including same-module functions placed after `fi`, via `ProgramSimulation.ContinuationAgreement`). -/
inductive HoistContRel {before after : ssa.SsaFunction} {facts next : opt.facts.Facts}
    {fi h : Usize} (edit : Hoist before after facts next fi h)
    (baseBefore baseAfter : Nat) (beforeEntry afterEntry : List ssa.ValId)
    (extLayout : Relocation) : Continuation → Continuation → Prop where
  | inMain (b row : Nat) {cS cT : Continuation} (dsts : List ssa.ValId) :
      HoistRowInBounds before h edit.index b row →
      cS.frame.point.modAtom = cT.frame.point.modAtom →
      cS.frame.point.modAtom = before.mod_atom.val →
      cS.frame.handlers = [] →
      cT.frame.handlers = [] →
      cS.frame.caught = cT.frame.caught →
      cS.frame.point.pc = CoreToFullSsa.blockPc before baseBefore b + row →
      cT.frame.point.pc = CoreToFullSsa.blockPc after baseAfter b +
        (if b = h.val ∧ edit.index.val < row then row - 1 else row) →
      ValuesExcept edit.rest (HoistExemptMain before edit) beforeEntry afterEntry cS.frame.regs cT.frame.regs →
      cS.workerDsts.getD [cS.dst] = dsts.map (CoreToFullSsa.slot beforeEntry) →
      cT.workerDsts.getD [cT.dst] = dsts.map (CoreToFullSsa.slot afterEntry) →
      (∀ d ∈ dsts, TablePreservesDstExcept edit.rest (HoistExemptMain before edit) d) →
      cS.callHandler = none → cT.callHandler = none →
      HoistContRel edit baseBefore baseAfter beforeEntry afterEntry extLayout cS cT
  | inFailure (b : Usize) (row : Nat) {cS cT : Continuation} (dsts : List ssa.ValId) :
      (∃ blk, before.blocks.val[b.val]? = some blk ∧ row ≤ blk.instrs.val.length) →
      FailureReachable before h (UScalar.cast .Usize edit.fail) b →
      cS.frame.point.modAtom = cT.frame.point.modAtom →
      cS.frame.point.modAtom = before.mod_atom.val →
      cS.frame.handlers = [] →
      cT.frame.handlers = [] →
      cS.frame.caught = cT.frame.caught →
      cS.frame.point.pc = CoreToFullSsa.blockPc before baseBefore b.val + row →
      cT.frame.point.pc = CoreToFullSsa.blockPc after baseAfter b.val + row →
      ValuesExcept edit.rest (HoistExemptFailure before edit) beforeEntry afterEntry cS.frame.regs cT.frame.regs →
      cS.workerDsts.getD [cS.dst] = dsts.map (CoreToFullSsa.slot beforeEntry) →
      cT.workerDsts.getD [cT.dst] = dsts.map (CoreToFullSsa.slot afterEntry) →
      (∀ d ∈ dsts, TablePreservesDstExcept edit.rest (HoistExemptFailure before edit) d) →
      cS.callHandler = none → cT.callHandler = none →
      HoistContRel edit baseBefore baseAfter beforeEntry afterEntry extLayout cS cT
  | inExternal {cS cT : Continuation} :
      ContinuationAgreement extLayout cS cT →
      HoistContRel edit baseBefore baseAfter beforeEntry afterEntry extLayout cS cT

theorem hoistContRel_handlers_empty {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {extLayout : Relocation} {stS stT : List Continuation}
    (hst : List.Forall₂ (HoistContRel edit baseBefore baseAfter beforeEntry afterEntry extLayout) stS stT) :
    (∀ c ∈ stS, c.frame.handlers = [] ∧ c.callHandler = none) ∧
      (∀ c ∈ stT, c.frame.handlers = [] ∧ c.callHandler = none) := by
  induction hst with
  | nil => exact ⟨fun _ hm => False.elim (List.not_mem_nil hm), fun _ hm => False.elim (List.not_mem_nil hm)⟩
  | @cons cS cT _ _ head _ ih =>
    have hhead : (cS.frame.handlers = [] ∧ cS.callHandler = none) ∧
        (cT.frame.handlers = [] ∧ cT.callHandler = none) := by
      cases head with
      | inMain _ _ _ _ _ _ hs ht _ _ _ _ _ _ _ ps pt => exact ⟨⟨hs, ps⟩, ⟨ht, pt⟩⟩
      | inFailure _ _ _ _ _ _ _ hs ht _ _ _ _ _ _ _ ps pt => exact ⟨⟨hs, ps⟩, ⟨ht, pt⟩⟩
      | inExternal hca =>
        exact ⟨⟨hca.frame.sourceHandlers, hca.plain.1⟩, ⟨hca.frame.targetHandlers, hca.plain.2⟩⟩
    refine ⟨fun c hm => ?_, fun c hm => ?_⟩
    · rcases List.mem_cons.mp hm with rfl | hrest
      · exact hhead.1
      · exact ih.1 c hrest
    · rcases List.mem_cons.mp hm with rfl | hrest
      · exact hhead.2
      · exact ih.2 c hrest

theorem unwind_empty_handlers (process : Process World) (exc : Exception)
    (frame : Frame) (stack : List Continuation) (hframe : frame.handlers = [])
    (hstack : ∀ c ∈ stack, c.frame.handlers = [] ∧ c.callHandler = none) :
    unwind process exc frame stack = .done [.evExit exc] (.exited exc) := by
  induction stack generalizing frame with
  | nil => rw [unwind, hframe]
  | cons caller rest ih =>
    rw [unwind, hframe]
    simp only [(hstack caller (List.mem_cons_self ..)).2]
    exact ih caller.frame (hstack caller (List.mem_cons_self ..)).1
      (fun c hm => hstack c (List.mem_cons_of_mem caller hm))

private theorem writeMany_eq_foldl (regs : RegFile) (dsts : List Nat) (vals : List FullVal) :
    regs.writeMany dsts vals =
      if dsts.length = vals.length then
        some ((dsts.zip vals).foldl (fun r (d, v) => r.write d v) regs)
      else none := by
  induction dsts generalizing regs vals with
  | nil => cases vals <;> rfl
  | cons d ds ih =>
    cases vals with
    | nil => rfl
    | cons v vs =>
      simp only [RegFile.writeMany, List.length_cons, Nat.add_right_cancel_iff,
        List.zip_cons_cons, List.foldl_cons]
      exact ih (regs.write d v) vs

/-- Frame metadata & per-frame call-stack agreement (`currentModule`, `List.Forall₂ HoistContRel`,
empty exception `handlers` matching `ProgramSimulation.FrameAgreement`, `caught`). -/
def HoistFrameMeta {before after : ssa.SsaFunction} {facts next : opt.facts.Facts}
    {fi h : Usize} (edit : Hoist before after facts next fi h)
    (baseBefore baseAfter : Nat) (beforeEntry afterEntry : List ssa.ValId)
    (extLayout : Relocation) (s t : State World) : Prop :=
  s.currentModule = t.currentModule ∧
  List.Forall₂ (HoistContRel edit baseBefore baseAfter beforeEntry afterEntry extLayout) s.stack t.stack ∧
  s.frame.handlers = [] ∧
  t.frame.handlers = [] ∧
  s.frame.caught = t.frame.caught ∧
  s.currentModule = before.mod_atom.val

theorem HoistFrameMeta.advance {before after : ssa.SsaFunction} {facts next : opt.facts.Facts}
    {fi h : Usize} {edit : Hoist before after facts next fi h}
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {extLayout : Relocation} {s t : State World}
    (h : HoistFrameMeta edit baseBefore baseAfter beforeEntry afterEntry extLayout s t) :
    HoistFrameMeta edit baseBefore baseAfter beforeEntry afterEntry extLayout s.advance t.advance := h

theorem HoistFrameMeta.withRegs {before after : ssa.SsaFunction} {facts next : opt.facts.Facts}
    {fi h : Usize} {edit : Hoist before after facts next fi h}
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {extLayout : Relocation} {s t : State World} {rS rT : RegFile}
    (h : HoistFrameMeta edit baseBefore baseAfter beforeEntry afterEntry extLayout s t) :
    HoistFrameMeta edit baseBefore baseAfter beforeEntry afterEntry extLayout
      (s.withRegs rS) (t.withRegs rT) := h

theorem HoistFrameMeta.charge_left (runtime : Runtime World) (cost : Nat)
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts}
    {fi h : Usize} {edit : Hoist before after facts next fi h}
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {extLayout : Relocation} {s t : State World}
    (h : HoistFrameMeta edit baseBefore baseAfter beforeEntry afterEntry extLayout s t) :
    HoistFrameMeta edit baseBefore baseAfter beforeEntry afterEntry extLayout
      (s.charge runtime cost).2 t := h

theorem HoistFrameMeta.charge_right (runtime : Runtime World) (cost : Nat)
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts}
    {fi h : Usize} {edit : Hoist before after facts next fi h}
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {extLayout : Relocation} {s t : State World}
    (h : HoistFrameMeta edit baseBefore baseAfter beforeEntry afterEntry extLayout s t) :
    HoistFrameMeta edit baseBefore baseAfter beforeEntry afterEntry extLayout
      s (t.charge runtime cost).2 := h

theorem HoistFrameMeta.charge (runtime : Runtime World) (cost : Nat)
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts}
    {fi h : Usize} {edit : Hoist before after facts next fi h}
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {extLayout : Relocation} {s t : State World}
    (h : HoistFrameMeta edit baseBefore baseAfter beforeEntry afterEntry extLayout s t) :
    HoistFrameMeta edit baseBefore baseAfter beforeEntry afterEntry extLayout
      (s.charge runtime cost).2 (t.charge runtime cost).2 := h

/-- **Full Machine-State Relation (`HoistStateRel`) across all execution phases of a `Hoist` edit:**
Bundles `HoistFrameMeta` (`currentModule`, per-frame `List.Forall₂ HoistContRel` call stack,
`handlers`, `caught`), `HoistProcessRel` / `SameProcess` (modulo scheduler `reds` + exact
plain-edge cursor heap push), `CoreToFullSsa.blockPc` PC alignment, and phase-exact
`ValuesExcept` register agreement:
- `main b row`: normal execution outside the hoisted window (`SameProcess s.process t.process`,
  `ValuesExcept edit.rest (HoistExemptMain before edit)`);
- `predHoisted pred row nm pending origVal addr`: on a plain predecessor `pred` right after
  `Site.inserted` wrote cursor `addr` into fresh `nm`, before crossing `hoistedJump`;
- `headerPrefix k hk pending origVal addr`: inside header block `h` at `0 ≤ k ≤ edit.index`
  (`ValuesExcept ... HoistExemptPrefix`, `HoistProcessRel`, `StartedUpToReds`);
- `failureRegion b row`: inside the `FailureReachable` failure region after `Site.failed`
  (`SameProcess s.process t.process`, `ValuesExcept ... HoistExemptFailure` exempting
  `edit.block.params.val` per `Hoist.failure_region`);
- `external`: execution outside `fi` (including same-module functions after `fi` with shifted
  `base` via `extLayout`, `FrameAgreement extLayout`, `List.Forall₂ HoistContRel`, and
  `SameProcess s.process t.process`). -/
inductive HoistStateRel {before after : ssa.SsaFunction} {facts next : opt.facts.Facts}
    {fi h : Usize} (edit : Hoist before after facts next fi h)
    (baseBefore baseAfter : Nat) (beforeEntry afterEntry : List ssa.ValId)
    (extLayout : Relocation) :
    State World → State World → Prop where
  | main (b row : Nat) {s t : State World} :
      HoistRowInBounds before h edit.index b row →
      HoistFrameMeta edit baseBefore baseAfter beforeEntry afterEntry extLayout s t →
      SameProcess s.process t.process →
      s.frame.point.pc = CoreToFullSsa.blockPc before baseBefore b + row →
      t.frame.point.pc = CoreToFullSsa.blockPc after baseAfter b +
        (if b = h.val ∧ edit.index.val < row then row - 1 else row) →
      ValuesExcept edit.rest (HoistExemptMain before edit) beforeEntry afterEntry s.frame.regs t.frame.regs →
      HoistStateRel edit baseBefore baseAfter beforeEntry afterEntry extLayout s t
  | predHoisted (inFail : Bool) (pred row : Nat) (origArg nm : ssa.ValId) (pending : Option BitSlice)
      (origVal : FullVal) (addr : Nat) {s t : State World} :
      HoistPredHoistedInfo edit inFail pred row origArg nm →
      HoistFrameMeta edit baseBefore baseAfter beforeEntry afterEntry extLayout s t →
      HoistProcessRel pending s.process t.process →
      StartedUpToReds s.process origVal addr t.process →
      s.frame.point.pc = CoreToFullSsa.blockPc before baseBefore pred + row →
      t.frame.point.pc = CoreToFullSsa.blockPc after baseAfter pred + (row + 1) →
      ValuesExcept edit.rest (HoistExemptBy before edit inFail) beforeEntry afterEntry s.frame.regs t.frame.regs →
      (CoreToFullSsa.operand beforeEntry origArg).read s.frame.regs = some origVal →
      (CoreToFullSsa.operand afterEntry nm).read t.frame.regs = some (.matchCtx addr) →
      HoistStateRel edit baseBefore baseAfter beforeEntry afterEntry extLayout s t
  | headerPrefix (k : Nat) (hk : k ≤ edit.index.val) (pending : Option BitSlice)
      (origVal : FullVal) (addr : Nat) {s t : State World} :
      HoistFrameMeta edit baseBefore baseAfter beforeEntry afterEntry extLayout s t →
      HoistProcessRel pending s.process t.process →
      StartedUpToReds s.process origVal addr t.process →
      s.frame.point.pc = CoreToFullSsa.blockPc before baseBefore h.val + k →
      t.frame.point.pc = CoreToFullSsa.blockPc after baseAfter h.val + k →
      ValuesExcept edit.rest (HoistExemptPrefix before edit) beforeEntry afterEntry s.frame.regs t.frame.regs →
      (CoreToFullSsa.operand beforeEntry edit.parameter).read s.frame.regs = some origVal →
      (CoreToFullSsa.operand afterEntry edit.parameter).read t.frame.regs = some (.matchCtx addr) →
      HoistStateRel edit baseBefore baseAfter beforeEntry afterEntry extLayout s t
  | failureRegion (b : Usize) (row : Nat) {s t : State World} :
      (∃ blk, before.blocks.val[b.val]? = some blk ∧ row ≤ blk.instrs.val.length) →
      FailureReachable before h (UScalar.cast .Usize edit.fail) b →
      HoistFrameMeta edit baseBefore baseAfter beforeEntry afterEntry extLayout s t →
      SameProcess s.process t.process →
      s.frame.point.pc = CoreToFullSsa.blockPc before baseBefore b.val + row →
      t.frame.point.pc = CoreToFullSsa.blockPc after baseAfter b.val + row →
      ValuesExcept edit.rest (HoistExemptFailure before edit) beforeEntry afterEntry s.frame.regs t.frame.regs →
      HoistStateRel edit baseBefore baseAfter beforeEntry afterEntry extLayout s t
  | external {s t : State World} :
      FrameAgreement extLayout s.frame t.frame →
      List.Forall₂ (HoistContRel edit baseBefore baseAfter beforeEntry afterEntry extLayout) s.stack t.stack →
      SameProcess s.process t.process →
      HoistStateRel edit baseBefore baseAfter beforeEntry afterEntry extLayout s t

/-- **Full-State Phase 1 (`main` / `failureRegion` → `predHoisted`, `Site.inserted`):**
Executing `Site.inserted` on a plain predecessor `pred` (at `row`, in either `main` when
`inFail = false` or `failureRegion` when `inFail = true`) advances into
`HoistStateRel.predHoisted inFail`, recording the exact `HoistProcessRel` heap delta and
`StartedUpToReds`. -/
theorem hoistStateRel_inserted_step {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h) (inFail : Bool)
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {extLayout : Relocation}
    {pred row : Nat} {origArg nm : ssa.ValId} {origVal : FullVal} {addr : Nat} {proc : Process World}
    {s t : State World}
    (hinfo : HoistPredHoistedInfo edit inFail pred row origArg nm)
    (hmeta : HoistFrameMeta edit baseBefore baseAfter beforeEntry afterEntry extLayout s t)
    (hproc : SameProcess s.process t.process)
    (hpcS : s.frame.point.pc = CoreToFullSsa.blockPc before baseBefore pred + row)
    (hpcT : t.frame.point.pc = CoreToFullSsa.blockPc after baseAfter pred + row)
    (hvals : ValuesExcept edit.rest (HoistExemptBy before edit inFail) beforeEntry afterEntry s.frame.regs t.frame.regs)
    (hfresh : ∀ id, ¬ HoistExemptBy before edit inFail id → edit.rest.val[id.val]?.getD id ≠ nm)
    (horigRead : (CoreToFullSsa.operand beforeEntry origArg).read s.frame.regs = some origVal)
    (hst : Started t.process origVal addr proc) :
    ∃ pending,
      HoistStateRel edit baseBefore baseAfter beforeEntry afterEntry extLayout
        s (startState t (CoreToFullSsa.slot afterEntry nm) addr proc) ∧
      HoistProcessRel pending s.process proc := by
  obtain ⟨hvals', hnm⟩ := hoistRel_inserted_step_exempt edit inFail hvals hfresh (addr := addr) (proc := proc)
  have hpcT' : (startState t (CoreToFullSsa.slot afterEntry nm) addr proc).frame.point.pc =
      CoreToFullSsa.blockPc after baseAfter pred + (row + 1) := by
    simp only [startState, State.withRegs, State.advance, State.atPc, hpcT]
    omega
  have hmeta' : HoistFrameMeta edit baseBefore baseAfter beforeEntry afterEntry extLayout
      s (startState t (CoreToFullSsa.slot afterEntry nm) addr proc) := hmeta
  have hEq := sameProcess_eq_with_reds hproc
  rcases hst with ⟨slice, rfl, rfl, rfl⟩ | ⟨rfl, hlive, rfl⟩
  · have hheapEq : s.process.heap = t.process.heap := by rw [hEq]
    have hpushSame : SameProcess { s.process with heap := s.process.heap.push ⟨slice, 0⟩ }
        { t.process with heap := t.process.heap.push ⟨slice, 0⟩ } := by
      rw [hEq]; rfl
    have hstUp : StartedUpToReds s.process (.bitstring slice) t.process.heap.size
        { t.process with heap := t.process.heap.push ⟨slice, 0⟩ } :=
      ⟨{ s.process with heap := s.process.heap.push ⟨slice, 0⟩ },
        Or.inl ⟨slice, rfl, congrArg Array.size hheapEq.symm, rfl⟩, hpushSame⟩
    exact ⟨some slice,
      HoistStateRel.predHoisted inFail pred row origArg nm (some slice) (.bitstring slice) t.process.heap.size
        hinfo hmeta' (.cursorPushed slice hpushSame) hstUp hpcS hpcT' hvals' horigRead hnm,
      .cursorPushed slice hpushSame⟩
  · have hliveS : s.process.heap[addr]?.isSome = true := by rw [hEq]; exact hlive
    have hstUp : StartedUpToReds s.process (.matchCtx addr) addr t.process :=
      ⟨s.process, Or.inr ⟨rfl, hliveS, rfl⟩, hproc⟩
    exact ⟨none,
      HoistStateRel.predHoisted inFail pred row origArg nm none (.matchCtx addr) addr
        hinfo hmeta' (.exact hproc) hstUp hpcS hpcT' hvals' horigRead hnm,
      .exact hproc⟩

/-- **Full-State Phase 2 (`predHoisted inFail → headerPrefix 0`, `Site.hoistedJump_of_soleUse`):**
Crossing the plain predecessor's rewritten `Jump h` edge transitions `predHoisted` (from either
`main` when `inFail = false` or `failureRegion` when `inFail = true`, since `Jump h` overwrites
every `edit.block.params.val`) directly into `HoistStateRel.headerPrefix 0`, preserving
`HoistProcessRel` and `StartedUpToReds` even when PC relocation flips jump direction! -/
theorem hoistStateRel_hoistedJump_step {runtime : Runtime World}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h) (inFail : Bool)
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {extLayout : Relocation}
    {pending : Option BitSlice} {origVal : FullVal} {addr : Nat}
    {hdrBlk : ssa.SsaBlock} {valsT : List FullVal} {s t : State World}
    (hhdrParams : hdrBlk.params = edit.block.params)
    (hmeta : HoistFrameMeta edit baseBefore baseAfter beforeEntry afterEntry extLayout s t)
    (hproc : HoistProcessRel pending s.process t.process)
    (hst : StartedUpToReds s.process origVal addr t.process)
    (hvals : ValuesExcept edit.rest (HoistExemptBy before edit inFail) beforeEntry afterEntry s.frame.regs t.frame.regs)
    (hlen : valsT.length = hdrBlk.params.val.length)
    (hpidx : edit.position.val < hdrBlk.params.val.length)
    (hparamAt : hdrBlk.params.val[edit.position.val]'hpidx = edit.parameter)
    (hparamLast : ∀ j (hj : j < hdrBlk.params.val.length), edit.position.val < j →
      hdrBlk.params.val[j]'hj ≠ edit.parameter)
    (hotherPres : ∀ j (hj : j < hdrBlk.params.val.length), j ≠ edit.position.val →
      hdrBlk.params.val[j]'hj ≠ edit.parameter →
      TablePreservesDstExcept edit.rest (HoistExemptPrefix before edit) (hdrBlk.params.val[j]'hj))
    (hparamNotAliased : ∀ id, ¬ HoistExemptPrefix before edit id →
      edit.rest.val[id.val]?.getD id ≠ edit.parameter)
    (hctxAt : valsT[edit.position.val]'(hlen.symm ▸ hpidx) = .matchCtx addr)
    (hhCast : (UScalar.cast .U32 h : ssa.BlockId).val = h.val) :
    HoistStateRel edit baseBefore baseAfter beforeEntry afterEntry extLayout
      (startFailureState runtime
        (s.withRegs (((hdrBlk.params.val.map (CoreToFullSsa.slot beforeEntry)).zip
          (valsT.set edit.position.val origVal)).foldl
          (fun regs (slot, v) => regs.write slot v) s.frame.regs))
        (CoreToFullSsa.blockPc before baseBefore (UScalar.cast .U32 h : ssa.BlockId).val))
      (startFailureState runtime
        (t.withRegs (((hdrBlk.params.val.map (CoreToFullSsa.slot afterEntry)).zip valsT).foldl
          (fun regs (slot, v) => regs.write slot v) t.frame.regs))
        (CoreToFullSsa.blockPc after baseAfter (UScalar.cast .U32 h : ssa.BlockId).val)) := by
  have hsetLen : (valsT.set edit.position.val origVal).length = hdrBlk.params.val.length := by
    rw [List.length_set, hlen]
  have hvals' : ValuesExcept edit.rest (HoistExemptPrefix before edit) beforeEntry afterEntry
      (((hdrBlk.params.val.map (CoreToFullSsa.slot beforeEntry)).zip
        (valsT.set edit.position.val origVal)).foldl
        (fun regs (slot, v) => regs.write slot v) s.frame.regs)
      (((hdrBlk.params.val.map (CoreToFullSsa.slot afterEntry)).zip valsT).foldl
        (fun regs (slot, v) => regs.write slot v) t.frame.regs) := by
    have hvalsPrefParams : ValuesExcept edit.rest
        (fun id => HoistExemptPrefix before edit id ∨ id ∈ hdrBlk.params.val)
        beforeEntry afterEntry s.frame.regs t.frame.regs := by
      intro id hid
      apply hvals id
      cases inFail with
      | false =>
        simp only [HoistExemptBy, Bool.false_eq_true, ↓reduceIte]
        rintro (h1 | h2)
        · exact hid (Or.inl (Or.inl h1))
        · exact hid (Or.inl (Or.inr (Or.inr h2)))
      | true =>
        simp only [HoistExemptBy, ↓reduceIte, HoistExemptFailure]
        rintro ((h1 | h2) | h3)
        · exact hid (Or.inl (Or.inl h1))
        · exact hid (Or.inl (Or.inr (Or.inr h2)))
        · exact hid (Or.inr (hhdrParams ▸ h3))
    refine foldl_write_restore_params hdrBlk.params.val
      (valsT.set edit.position.val origVal) valsT hvalsPrefParams hsetLen hlen (fun j hj => ?_)
    refine ⟨?_, ?_⟩
    · by_cases hjp : hdrBlk.params.val[j]'hj = edit.parameter
      · exact Or.inl (Or.inl hjp)
      · have hjNe : j ≠ edit.position.val := fun heq => by subst heq; exact hjp hparamAt
        refine Or.inr ⟨hotherPres j hj hjNe hjp, ?_⟩
        rw [List.getElem_set_ne (Ne.symm hjNe)]
    · intro hex
      by_cases hjp : hdrBlk.params.val[j]'hj = edit.parameter
      · rw [hjp]
        exact ⟨fun id hid heq => hid (Or.inl heq), hparamNotAliased⟩
      · have hjNe : j ≠ edit.position.val := fun heq => by subst heq; exact hjp hparamAt
        have hpr := hotherPres j hj hjNe hjp
        exact ⟨fun id hid heq => hid (heq ▸ hex), fun id hid => hpr.2 id hid (fun heq => hid (heq ▸ hex))⟩
  have hpS : (CoreToFullSsa.operand beforeEntry edit.parameter).read
      (((hdrBlk.params.val.map (CoreToFullSsa.slot beforeEntry)).zip
        (valsT.set edit.position.val origVal)).foldl
        (fun regs (slot, v) => regs.write slot v) s.frame.regs) = some origVal := by
    refine foldl_write_get_unique hpidx hsetLen hparamAt ?_ hparamLast
    rw [List.getElem_set_self]
  have hpT : (CoreToFullSsa.operand afterEntry edit.parameter).read
      (((hdrBlk.params.val.map (CoreToFullSsa.slot afterEntry)).zip valsT).foldl
        (fun regs (slot, v) => regs.write slot v) t.frame.regs) = some (.matchCtx addr) := by
    rw [← hctxAt]
    exact foldl_write_get_unique hpidx hlen hparamAt rfl hparamLast
  by_cases hbS : CoreToFullSsa.blockPc before baseBefore (UScalar.cast .U32 h : ssa.BlockId).val ≤ s.frame.point.pc <;>
  by_cases hbT : CoreToFullSsa.blockPc after baseAfter (UScalar.cast .U32 h : ssa.BlockId).val ≤ t.frame.point.pc
  · simp only [startFailureState, State.withRegs, hbS, hbT, ↓reduceIte]
    exact HoistStateRel.headerPrefix 0 (Nat.zero_le _) pending origVal addr
      hmeta (hproc.charge_preserve runtime 1) (hst.charge_preserve runtime 1)
      (by simp [State.atPc, State.charge, hhCast])
      (by simp [State.atPc, State.charge, hhCast])
      hvals' hpS hpT
  · simp only [startFailureState, State.withRegs, hbS, hbT, ↓reduceIte]
    exact HoistStateRel.headerPrefix 0 (Nat.zero_le _) pending origVal addr
      hmeta (hproc.charge_left runtime 1) (hst.charge_left runtime 1)
      (by simp [State.atPc, State.charge, hhCast])
      (by simp [State.atPc, hhCast])
      hvals' hpS hpT
  · simp only [startFailureState, State.withRegs, hbS, hbT, ↓reduceIte]
    exact HoistStateRel.headerPrefix 0 (Nat.zero_le _) pending origVal addr
      hmeta (hproc.charge_right runtime 1) (hst.charge_right runtime 1)
      (by simp [State.atPc, hhCast])
      (by simp [State.atPc, State.charge, hhCast])
      hvals' hpS hpT
  · simp only [startFailureState, State.withRegs, hbS, hbT, ↓reduceIte]
    exact HoistStateRel.headerPrefix 0 (Nat.zero_le _) pending origVal addr
      hmeta hproc hst
      (by simp [State.atPc, hhCast])
      (by simp [State.atPc, hhCast])
      hvals' hpS hpT

/-- **Full-State Phase 2b (`main` / `failureRegion` → `headerPrefix 0`, `HasContextEdge`):**
Direct corollary of `hoistStateRel_hoistedJump_step` when a context edge (from either `main` or
`failureRegion`) jumps back to `h` with `SameProcess s.process t.process` and
`valsT[edit.position] = .matchCtx addr` live on the heap. -/
theorem hoistStateRel_contextEdge_step {runtime : Runtime World}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h) (inFail : Bool)
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {extLayout : Relocation}
    {addr : Nat} {hdrBlk : ssa.SsaBlock} {valsT : List FullVal} {s t : State World}
    (hhdrParams : hdrBlk.params = edit.block.params)
    (hmeta : HoistFrameMeta edit baseBefore baseAfter beforeEntry afterEntry extLayout s t)
    (hproc : SameProcess s.process t.process)
    (hlive : s.process.heap[addr]?.isSome = true)
    (hvals : ValuesExcept edit.rest (HoistExemptBy before edit inFail) beforeEntry afterEntry s.frame.regs t.frame.regs)
    (hlen : valsT.length = hdrBlk.params.val.length)
    (hpidx : edit.position.val < hdrBlk.params.val.length)
    (hparamAt : hdrBlk.params.val[edit.position.val]'hpidx = edit.parameter)
    (hparamLast : ∀ j (hj : j < hdrBlk.params.val.length), edit.position.val < j →
      hdrBlk.params.val[j]'hj ≠ edit.parameter)
    (hotherPres : ∀ j (hj : j < hdrBlk.params.val.length), j ≠ edit.position.val →
      hdrBlk.params.val[j]'hj ≠ edit.parameter →
      TablePreservesDstExcept edit.rest (HoistExemptPrefix before edit) (hdrBlk.params.val[j]'hj))
    (hparamNotAliased : ∀ id, ¬ HoistExemptPrefix before edit id →
      edit.rest.val[id.val]?.getD id ≠ edit.parameter)
    (hctxAt : valsT[edit.position.val]'(hlen.symm ▸ hpidx) = .matchCtx addr)
    (hhCast : (UScalar.cast .U32 h : ssa.BlockId).val = h.val) :
    HoistStateRel edit baseBefore baseAfter beforeEntry afterEntry extLayout
      (startFailureState runtime
        (s.withRegs (((hdrBlk.params.val.map (CoreToFullSsa.slot beforeEntry)).zip valsT).foldl
          (fun regs (slot, v) => regs.write slot v) s.frame.regs))
        (CoreToFullSsa.blockPc before baseBefore (UScalar.cast .U32 h : ssa.BlockId).val))
      (startFailureState runtime
        (t.withRegs (((hdrBlk.params.val.map (CoreToFullSsa.slot afterEntry)).zip valsT).foldl
          (fun regs (slot, v) => regs.write slot v) t.frame.regs))
        (CoreToFullSsa.blockPc after baseAfter (UScalar.cast .U32 h : ssa.BlockId).val)) := by
  have h := hoistStateRel_hoistedJump_step (runtime := runtime) edit inFail hhdrParams hmeta
    (.exact hproc) ⟨s.process, Or.inr ⟨rfl, hlive, rfl⟩, hproc⟩
    hvals hlen hpidx hparamAt hparamLast hotherPres hparamNotAliased hctxAt hhCast
  simpa only [← hctxAt, List.set_getElem_self] using h

/-- **Direct `WholeFunctionSite` Discharge for the Entire Header Prefix (`0 ≤ k < edit.index`):**
Uses `header_start_shape edit.selected`, `Hoist.substituted_rows`, `hoist_trimmed_getElem_lt`,
and `codeAt_instr_of_function` to discharge EVERY instruction `k < edit.index.val` in header
block `h` (both `.Line` and `.RedsCheck`, even under a plain-edge cursor heap delta and
differing reduction budgets!) directly into `WholeFunctionSite` and advance
`HoistStateRel.headerPrefix k → HoistStateRel.headerPrefix (k + 1)`. -/
theorem hoistStateRel_headerPrefix_site {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    {baseBefore baseAfter : Nat} {localBefore localAfter : ssa.FuncId → Option Nat}
    {linkBefore linkAfter : CoreToFullSsa.Link} {extLayout : Relocation}
    {arrS arrT : Array Block} {entryBlkS entryBlkT : ssa.SsaBlock}
    {k : Nat} (hkLt : k < edit.index.val)
    {pending : Option BitSlice} {origVal : FullVal} {addr : Nat} {s t : State World}
    (hfuncS : CoreToFullSsa.function before baseBefore localBefore linkBefore = some arrS)
    (hfuncT : CoreToFullSsa.function after baseAfter localAfter linkAfter = some arrT)
    (hplacedS : ∀ off (hoff : off < arrS.size), (source.blocks s.currentModule)[baseBefore + off]? = some (arrS[off]'hoff))
    (hplacedT : ∀ off (hoff : off < arrT.size), (target.blocks t.currentModule)[baseAfter + off]? = some (arrT[off]'hoff))
    (hentryS : before.blocks.val.head? = some entryBlkS)
    (hentryT : after.blocks.val.head? = some entryBlkT)
    (hinsHdrEq : edit.insertedHeader.instrs.val[k]? = edit.block.instrs.val[k]?)
    (hmeta : HoistFrameMeta edit baseBefore baseAfter entryBlkS.params.val entryBlkT.params.val extLayout s t)
    (hproc : HoistProcessRel pending s.process t.process)
    (hst : StartedUpToReds s.process origVal addr t.process)
    (hpcS : s.frame.point.pc = CoreToFullSsa.blockPc before baseBefore h.val + k)
    (hpcT : t.frame.point.pc = CoreToFullSsa.blockPc after baseAfter h.val + k)
    (hvals : ValuesExcept edit.rest (HoistExemptPrefix before edit) entryBlkS.params.val entryBlkT.params.val
      s.frame.regs t.frame.regs)
    (hpS : (CoreToFullSsa.operand entryBlkS.params.val edit.parameter).read s.frame.regs = some origVal)
    (hpT : (CoreToFullSsa.operand entryBlkT.params.val edit.parameter).read t.frame.regs = some (.matchCtx addr)) :
    WholeFunctionSite runtime source target edit hsole
      (HoistStateRel edit baseBefore baseAfter entryBlkS.params.val entryBlkT.params.val extLayout) s t := by
  have hidxLt : edit.index.val < edit.block.instrs.val.length :=
    (List.getElem?_eq_some_iff.mp edit.start).1
  have hkS : k < edit.block.instrs.val.length := Nat.lt_trans hkLt hidxLt
  have hcodeS := codeAt_instr_of_function hfuncS hplacedS hentryS edit.atHeader hkS hpcS
  -- Derive `after.blocks.val[h.val]?` and its `k`-th instruction directly from `Hoist.substituted_rows`:
  have hclrLt : h.val < edit.cleared.val.length := (List.getElem?_eq_some_iff.mp edit.reopened).1
  have hprepH : edit.prepared.blocks.val[h.val]? = some { edit.emptyHeader with instrs := edit.trimmed } := by
    rw [edit.preparedEq, alloc.vec.Vec.set_val_eq, List.getElem?_set_self hclrLt]
  obtain ⟨hdrBlkT, hhdrT, _, _, hrowsT, _⟩ := edit.substituted_rows hprepH
  have htrimK : edit.trimmed.val[k]? = some (edit.block.instrs.val[k]'hkS) := by
    rw [hoist_trimmed_getElem_lt edit hkLt, hinsHdrEq, List.getElem?_eq_getElem hkS]
  obtain ⟨newInstr, hnewAt, hnewSubst⟩ := hrowsT.2 k (edit.block.instrs.val[k]'hkS) htrimK
  have hkT : k < hdrBlkT.instrs.val.length := (List.getElem?_eq_some_iff.mp hnewAt).1
  have hcodeT := codeAt_instr_of_function hfuncT hplacedT hentryT hhdrT hkT hpcT
  have hinsTEq : hdrBlkT.instrs.val[k]'hkT = newInstr :=
    Option.some.inj ((List.getElem?_eq_getElem hkT).symm.trans hnewAt)
  rw [hinsTEq] at hcodeT
  have hpref := (header_start_shape edit.selected).2 k (edit.block.instrs.val[k]'hkS) hkLt
    (by simpa only [BeamcProofs.Ssa.deref_val] using List.getElem?_eq_getElem hkS)
  rcases hpref with ⟨cost, hrc⟩ | ⟨line, hln⟩
  · rw [hrc] at hcodeS hnewSubst
    have hnewEq : newInstr = .RedsCheck cost := (Result.ok_injective hnewSubst).symm
    rw [hnewEq] at hcodeT
    simp only [CoreToFullSsa.instr] at hcodeS hcodeT
    refine WholeFunctionSite.headerPrefixRedsCheck hcodeS hcodeT ?_
    exact HoistStateRel.headerPrefix (k + 1) hkLt pending origVal addr
      (hmeta.charge runtime cost.val).advance
      (hproc.charge_preserve runtime cost.val)
      (hst.charge_preserve runtime cost.val)
      (by simp [State.advance, State.atPc, State.charge, hpcS, Nat.add_assoc])
      (by simp [State.advance, State.atPc, State.charge, hpcT, Nat.add_assoc])
      hvals hpS hpT
  · rw [hln] at hcodeS hnewSubst
    have hnewEq : newInstr = .Line line := (Result.ok_injective hnewSubst).symm
    rw [hnewEq] at hcodeT
    simp only [CoreToFullSsa.instr] at hcodeS hcodeT
    refine WholeFunctionSite.headerPrefixLine hcodeS hcodeT ?_
    exact HoistStateRel.headerPrefix (k + 1) hkLt pending origVal addr
      hmeta.advance hproc hst
      (by simp [State.advance, State.atPc, hpcS, Nat.add_assoc])
      (by simp [State.advance, State.atPc, hpcT, Nat.add_assoc])
      hvals hpS hpT

/-- **Direct `WholeFunctionSite.removed` Discharge at `(h, edit.index)` (`headerPrefix edit.index → main`):**
Constructively builds `StartAt source before s h.val edit.index.val edit.result edit.parameter edit.fail`
from `edit.start`, `header_start_shape edit.selected`, `codeAt_instr_of_function`, and `start_projection`;
consumes the removed `BsStartMatch` on `s` (closing the `HoistProcessRel` cursor heap delta back to
`SameProcess procS' t.process` and bringing `edit.result` into `HoistExemptMain` via
`hoistRel_removed_to_main`), and hands the exact `HoistStateRel.main h.val (edit.index.val + 1)`
state pair to the continuation! -/
theorem hoistStateRel_removed_site {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    {baseBefore baseAfter : Nat} {localBefore : ssa.FuncId → Option Nat}
    {linkBefore : CoreToFullSsa.Link} {extLayout : Relocation}
    {arrS : Array Block} {entryBlkS failBlk : ssa.SsaBlock} {afterEntry : List ssa.ValId}
    {origVal : FullVal} {addr : Nat} {s t : State World}
    (hfuncS : CoreToFullSsa.function before baseBefore localBefore linkBefore = some arrS)
    (hplacedS : ∀ off (hoff : off < arrS.size), (source.blocks s.currentModule)[baseBefore + off]? = some (arrS[off]'hoff))
    (hentryS : before.blocks.val.head? = some entryBlkS)
    (hfailBlk : before.blocks.val[edit.fail.val]? = some failBlk)
    (hfailNoParams : failBlk.params.val = [])
    (hmapRes : edit.rest.val[edit.result.val]?.getD edit.result = edit.parameter)
    (hmeta : HoistFrameMeta edit baseBefore baseAfter entryBlkS.params.val afterEntry extLayout s t)
    (hst : StartedUpToReds s.process origVal addr t.process)
    (hpcS : s.frame.point.pc = CoreToFullSsa.blockPc before baseBefore h.val + edit.index.val)
    (hpcT : t.frame.point.pc = CoreToFullSsa.blockPc after baseAfter h.val + edit.index.val)
    (hvals : ValuesExcept edit.rest (HoistExemptPrefix before edit) entryBlkS.params.val afterEntry
      s.frame.regs t.frame.regs)
    (hpS : (CoreToFullSsa.operand entryBlkS.params.val edit.parameter).read s.frame.regs = some origVal)
    (hpT : (CoreToFullSsa.operand afterEntry edit.parameter).read t.frame.regs = some (.matchCtx addr))
    (hcont : ∀ s',
      HoistStateRel edit baseBefore baseAfter entryBlkS.params.val afterEntry extLayout s' t →
      MatchStep (step runtime source)
        (HoistStateRel edit baseBefore baseAfter entryBlkS.params.val afterEntry extLayout) s'
        (step runtime target t)) :
    WholeFunctionSite runtime source target edit hsole
      (HoistStateRel edit baseBefore baseAfter entryBlkS.params.val afterEntry extLayout) s t := by
  have hidxLt : edit.index.val < edit.block.instrs.val.length :=
    (List.getElem?_eq_some_iff.mp edit.start).1
  have hcodeS := codeAt_instr_of_function hfuncS hplacedS hentryS edit.atHeader hidxLt hpcS
  have hinsEq : edit.block.instrs.val[edit.index.val]'hidxLt =
      .Prim edit.dsts .BsStartMatch edit.args (some edit.fail) :=
    Option.some.inj ((List.getElem?_eq_getElem hidxLt).symm.trans edit.start)
  rw [hinsEq] at hcodeS
  obtain ⟨⟨instr, hinsAt, dsts', args', fail', hins', hdstsLen', hargsLen'⟩, _⟩ :=
    header_start_shape edit.selected
  have hsame : instr = .Prim edit.dsts .BsStartMatch edit.args (some edit.fail) := by
    rw [BeamcProofs.Ssa.deref_val] at hinsAt
    exact Option.some.inj (hinsAt.symm.trans edit.start)
  rw [hsame] at hins'
  cases hins'
  have hdstsEq : edit.dsts.val = [edit.result] := by
    cases hd : edit.dsts.val with
    | nil => simp [hd] at hdstsLen'
    | cons d ds =>
      cases ds with
      | nil =>
        have h0 := edit.dst
        simp [hd] at h0
        simp [h0]
      | cons _ _ => simp [hd] at hdstsLen'
  have hargsEq : edit.args.val = [edit.parameter] := by
    cases ha : edit.args.val with
    | nil => simp [ha] at hargsLen'
    | cons a argTail =>
      cases argTail with
      | nil =>
        have h0 := edit.arg
        simp [ha] at h0
        simp [h0]
      | cons _ _ => simp [ha] at hargsLen'
  have hproj := start_projection baseBefore entryBlkS.params.val linkBefore hfailBlk hfailNoParams
    hdstsEq hargsEq
  rw [hproj] at hcodeS
  obtain ⟨procS', hst', hprocSame⟩ := hst
  let row : StartAt source before s h.val edit.index.val edit.result edit.parameter edit.fail :=
    ⟨baseBefore, entryBlkS.params.val, hpcS, hcodeS⟩
  refine WholeFunctionSite.removed row hpS hst' ?_
  apply hcont (startState s row.dstSlot addr procS')
  have hvalsMain := hoistRel_removed_to_main edit hvals hpT hmapRes (proc := procS')
  have hpcS' : (startState s row.dstSlot addr procS').frame.point.pc =
      CoreToFullSsa.blockPc before baseBefore h.val + (edit.index.val + 1) := by
    simp only [startState, State.withRegs, State.advance, State.atPc, hpcS, Nat.add_assoc]
  have hpcT' : t.frame.point.pc = CoreToFullSsa.blockPc after baseAfter h.val +
      (if h.val = h.val ∧ edit.index.val < edit.index.val + 1 then edit.index.val + 1 - 1 else edit.index.val + 1) := by
    simpa only [Nat.lt_succ_self, and_self, ↓reduceIte, Nat.add_sub_cancel] using hpcT
  have hboundsMain : HoistRowInBounds before h edit.index h.val (edit.index.val + 1) :=
    ⟨⟨edit.block, edit.atHeader, Nat.succ_le_of_lt (List.getElem?_eq_some_iff.mp edit.start).1⟩,
      fun _ => Nat.lt_succ_self _⟩
  exact HoistStateRel.main h.val (edit.index.val + 1) hboundsMain hmeta hprocSame hpcS' hpcT' hvalsMain

/-! ### Full `HoistStateRel` → `WholeFunctionSite` Dispatch (`failed`, `main` & `failureRegion`) -/

private theorem sameProcess_startFailureState (runtime : Runtime World)
    {s t : State World} {pcS pcT : Nat} (hproc : SameProcess s.process t.process) :
    SameProcess (startFailureState runtime s pcS).process (startFailureState runtime t pcT).process := by
  unfold startFailureState
  by_cases h1 : pcS ≤ s.frame.point.pc <;> by_cases h2 : pcT ≤ t.frame.point.pc <;>
    simp only [h1, h2, ↓reduceIte, State.atPc]
  · exact sameProcess_charge_right runtime 1 (sameProcess_charge_left runtime 1 hproc)
  · exact sameProcess_charge_left runtime 1 hproc
  · exact sameProcess_charge_right runtime 1 hproc
  · exact hproc

private theorem hoistFrameMeta_startFailureState (runtime : Runtime World)
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {extLayout : Relocation} {s t : State World} {pcS pcT : Nat}
    (hmeta : HoistFrameMeta edit baseBefore baseAfter beforeEntry afterEntry extLayout s t) :
    HoistFrameMeta edit baseBefore baseAfter beforeEntry afterEntry extLayout
      (startFailureState runtime s pcS) (startFailureState runtime t pcT) := by
  unfold startFailureState
  by_cases h1 : pcS ≤ s.frame.point.pc <;> by_cases h2 : pcT ≤ t.frame.point.pc <;>
    simp only [h1, h2, ↓reduceIte, State.atPc, State.charge] <;> exact hmeta

private theorem startFailureState_pc (runtime : Runtime World) (s : State World) (pc : Nat) :
    (startFailureState runtime s pc).frame.point.pc = pc := by
  unfold startFailureState
  by_cases h1 : pc ≤ s.frame.point.pc <;> simp [h1, State.atPc, State.charge]

private theorem startFailureState_regs (runtime : Runtime World) (s : State World) (pc : Nat) :
    (startFailureState runtime s pc).frame.regs = s.frame.regs := by
  unfold startFailureState
  by_cases h1 : pc ≤ s.frame.point.pc <;> simp [h1, State.atPc, State.charge]

/-- **Direct `WholeFunctionSite.failed` Discharge (`main` / `failureRegion` → `failureRegion edit.fail 0`):**
When the hoisted `BsStartMatch` on a plain predecessor rejects `input`, `source` runs `Segment`
to `atHeader` (crossing `Jump h` + header prefix `.RedsCheck`/`.Line` and failing to `edit.fail`),
while `target` fails directly from `pred` to `edit.fail`. Lands directly in
`HoistStateRel.failureRegion (UScalar.cast .Usize edit.fail) 0` via `FailureReachable.start`,
`SameProcess`, and `HoistExemptFailure`. -/
theorem hoistStateRel_failed_site {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {extLayout : Relocation} {s t atHeader : State World} {costs : List Nat} {input : FullVal}
    (old : StartAt source before atHeader h.val edit.index.val edit.result edit.parameter edit.fail)
    (row : InsertedAt target t edit)
    (hseg : Segment runtime source s costs atHeader)
    (hreadS : old.input.read atHeader.frame.regs = some input)
    (hreadT : row.start.input.read t.frame.regs = some input)
    (hrej : RejectsStart atHeader.process input)
    (hproc : SameProcess atHeader.process t.process)
    (hmeta : HoistFrameMeta edit baseBefore baseAfter beforeEntry afterEntry extLayout atHeader t)
    (hvals : ValuesExcept edit.rest (HoistExemptFailure before edit) beforeEntry afterEntry
      atHeader.frame.regs t.frame.regs)
    (hbaseS : old.base = baseBefore) (hbaseT : row.start.base = baseAfter)
    (hfailBlk : ∃ failBlk, before.blocks.val[edit.fail.val]? = some failBlk)
    (hfailCast : (UScalar.cast .Usize edit.fail : Usize).val = edit.fail.val) :
    WholeFunctionSite runtime source target edit hsole
      (HoistStateRel edit baseBefore baseAfter beforeEntry afterEntry extLayout) s t := by
  have hheap : atHeader.process.heap = t.process.heap := by
    rw [sameProcess_eq_with_reds hproc]
  obtain ⟨failBlk, hfailBlkAt⟩ := hfailBlk
  refine WholeFunctionSite.failed old row hseg hreadS hreadT hrej hheap ?_
  refine HoistStateRel.failureRegion (UScalar.cast .Usize edit.fail) 0
    ⟨failBlk, hfailCast.symm ▸ hfailBlkAt, Nat.zero_le _⟩ FailureReachable.start
    (hoistFrameMeta_startFailureState runtime hmeta)
    (sameProcess_startFailureState runtime hproc)
    ?_ ?_ ?_
  · rw [startFailureState_pc, StartAt.failPC, hbaseS, hfailCast, Nat.add_zero]
  · rw [startFailureState_pc, StartAt.failPC, hbaseT, hfailCast, Nat.add_zero]
  · rw [startFailureState_regs, startFailureState_regs]
    exact hvals

private theorem hoistStateRel_of_phase {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {extLayout : Relocation}
    (inFail : Bool) (b : Usize) (row : Nat) {s t : State World}
    (hbounds : HoistRowInBounds before h edit.index b.val row)
    (hfailReach : inFail = true → FailureReachable before h (UScalar.cast .Usize edit.fail) b)
    (hnoShiftFail : inFail = true → b.val ≠ h.val)
    (hmeta : HoistFrameMeta edit baseBefore baseAfter beforeEntry afterEntry extLayout s t)
    (hproc : SameProcess s.process t.process)
    (hpcS : s.frame.point.pc = CoreToFullSsa.blockPc before baseBefore b.val + row)
    (hpcT : t.frame.point.pc = CoreToFullSsa.blockPc after baseAfter b.val +
      (if b.val = h.val ∧ edit.index.val < row then row - 1 else row))
    (hvals : ValuesExcept edit.rest (HoistExemptBy before edit inFail) beforeEntry afterEntry
      s.frame.regs t.frame.regs) :
    HoistStateRel edit baseBefore baseAfter beforeEntry afterEntry extLayout s t := by
  cases inFail with
  | false =>
    exact HoistStateRel.main b.val row hbounds hmeta hproc hpcS hpcT hvals
  | true =>
    have hne : b.val ≠ h.val := hnoShiftFail rfl
    have hpcT' : t.frame.point.pc = CoreToFullSsa.blockPc after baseAfter b.val + row := by
      simpa [hne] using hpcT
    exact HoistStateRel.failureRegion b row hbounds.1 (hfailReach rfl) hmeta hproc hpcS hpcT' hvals

/-- **Direct `WholeFunctionSite.retainedPrim` Discharge (`main` & `failureRegion`):**
Uniformly discharges ANY retained `.prim` instruction at `(b, row)` (with `¬ (b = h ∧ row ≤ edit.index)`)
in BOTH `main` (`inFail = false`) and `failureRegion` (`inFail = true`):
- Derives `codeAt` on `source` and `target` directly via `codeAt_instr_of_function`;
- Advances `(b, row) → (b, row + 1)` cleanly (including the `-1` header suffix shift when `b = h ∧ edit.index < row`);
- Discharges `failBlock = none` exceptions **automatically** via `unwind_empty_handlers` +
  `hoistContRel_handlers_empty` (ZERO external hypothesis needed!);
- Discharges `failBlock = some` side-exits via `hfailTarget`. -/
theorem hoistStateRel_retainedPrim_site {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (inFail : Bool)
    {baseBefore baseAfter : Nat} {localBefore localAfter : ssa.FuncId → Option Nat}
    {linkBefore linkAfter : CoreToFullSsa.Link} {extLayout : Relocation}
    {arrS arrT : Array Block} {entryBlkS entryBlkT blkS blkT : ssa.SsaBlock}
    {b : Usize} {row : Nat} {ins ins' : ssa.SsaInstr} {us : Specret.Values}
    {pbS pbT : PrimBlock} {s t : State World}
    (hfailReach : inFail = true → FailureReachable before h (UScalar.cast .Usize edit.fail) b)
    (hnoShiftFail : inFail = true → b.val ≠ h.val)
    (hfuncS : CoreToFullSsa.function before baseBefore localBefore linkBefore = some arrS)
    (hfuncT : CoreToFullSsa.function after baseAfter localAfter linkAfter = some arrT)
    (hplacedS : ∀ off (hoff : off < arrS.size), (source.blocks s.currentModule)[baseBefore + off]? = some (arrS[off]'hoff))
    (hplacedT : ∀ off (hoff : off < arrT.size), (target.blocks t.currentModule)[baseAfter + off]? = some (arrT[off]'hoff))
    (hentryS : before.blocks.val.head? = some entryBlkS)
    (hentryT : after.blocks.val.head? = some entryBlkT)
    (hblkS : before.blocks.val[b.val]? = some blkS)
    (hblkT : after.blocks.val[b.val]? = some blkT)
    (hrowS : row < blkS.instrs.val.length)
    (hrowT : (if b.val = h.val ∧ edit.index.val < row then row - 1 else row) < blkT.instrs.val.length)
    (hinsS : blkS.instrs.val[row]'hrowS = ins)
    (hinsT : blkT.instrs.val[if b.val = h.val ∧ edit.index.val < row then row - 1 else row]'hrowT = ins')
    (hnotHeaderPrefix : b.val = h.val → edit.index.val < row)
    (huses : opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us)
    (hsubst : opt.ir.instr_subst_uses ins edit.rest = ok ins')
    (hvt : ∀ (v : ssa.ValId) ty, before.val_types.val[v.val]? = some ty → after.val_types.val[v.val]? = some ty)
    (hlit : ∀ id, linkAfter.literal id = linkBefore.literal id)
    (hprojS : CoreToFullSsa.instr before baseBefore entryBlkS.params.val ins linkBefore = some (.prim pbS))
    (hprojT : CoreToFullSsa.instr after baseAfter entryBlkT.params.val ins' linkAfter = some (.prim pbT))
    (hop : pbS.op = pbT.op)
    (hmeta : HoistFrameMeta edit baseBefore baseAfter entryBlkS.params.val entryBlkT.params.val extLayout s t)
    (hproc : SameProcess s.process t.process)
    (hpcS : s.frame.point.pc = CoreToFullSsa.blockPc before baseBefore b.val + row)
    (hpcT : t.frame.point.pc = CoreToFullSsa.blockPc after baseAfter b.val +
      (if b.val = h.val ∧ edit.index.val < row then row - 1 else row))
    (hvals : ValuesExcept edit.rest (HoistExemptBy before edit inFail)
      entryBlkS.params.val entryBlkT.params.val s.frame.regs t.frame.regs)
    (hexempt : ∀ u ∈ us.val, u ≠ edit.parameter → ¬ HoistExemptBy before edit inFail u)
    (hdsts : ∀ dsts : List ssa.ValId,
      pbS.replacements = dsts.map (CoreToFullSsa.slot entryBlkS.params.val) →
      pbT.replacements = dsts.map (CoreToFullSsa.slot entryBlkT.params.val) →
      ∀ d ∈ dsts, TablePreservesDstExcept edit.rest (HoistExemptBy before edit inFail) d)
    (hfailTarget : match pbS.failBlock, pbT.failBlock with
      | some pS, some pT =>
        ∃ (fb : Usize),
          (∃ failBlk, before.blocks.val[fb.val]? = some failBlk) ∧
          fb.val ≠ h.val ∧
          (inFail = true → FailureReachable before h (UScalar.cast .Usize edit.fail) fb) ∧
          pS = CoreToFullSsa.blockPc before baseBefore fb.val ∧
          pT = CoreToFullSsa.blockPc after baseAfter fb.val
      | none, none => True
      | _, _ => False) :
    WholeFunctionSite runtime source target edit hsole
      (HoistStateRel edit baseBefore baseAfter entryBlkS.params.val entryBlkT.params.val extLayout) s t := by
  have hne : ¬ (b.val = h.val ∧ row = edit.index.val) := fun ⟨hbh, hri⟩ =>
    Nat.lt_irrefl _ (hri ▸ hnotHeaderPrefix hbh)
  have hcodeS : CoreToFullSsa.codeAt source s = some (.prim pbS) := by
    rw [codeAt_instr_of_function hfuncS hplacedS hentryS hblkS hrowS hpcS, hinsS, hprojS]
  have hcodeT : CoreToFullSsa.codeAt target t = some (.prim pbT) := by
    rw [codeAt_instr_of_function hfuncT hplacedT hentryT hblkT hrowT hpcT, hinsT, hprojT]
  refine WholeFunctionSite.retainedPrim hblkS (hinsS ▸ List.getElem?_eq_getElem hrowS) hne
    huses hsubst hvt hlit hprojS hprojT hop hcodeS hcodeT hmeta.1 hproc hvals hexempt hdsts ?_ ?_
  · intro procS procT rS rT hproc' hvals'
    have hmeta' : HoistFrameMeta edit baseBefore baseAfter entryBlkS.params.val entryBlkT.params.val extLayout
        ({ s with process := procS }.advance.withRegs rS) ({ t with process := procT }.advance.withRegs rT) :=
      hmeta
    have hpcS' : ({ s with process := procS }.advance.withRegs rS).frame.point.pc =
        CoreToFullSsa.blockPc before baseBefore b.val + (row + 1) := by
      simp only [State.withRegs, State.advance, State.atPc, hpcS, Nat.add_assoc]
    have hpcT' : ({ t with process := procT }.advance.withRegs rT).frame.point.pc =
        CoreToFullSsa.blockPc after baseAfter b.val +
          (if b.val = h.val ∧ edit.index.val < row + 1 then row + 1 - 1 else row + 1) := by
      simp only [State.withRegs, State.advance, State.atPc, hpcT]
      by_cases hbh : b.val = h.val
      · have hgt := hnotHeaderPrefix hbh
        have hgt1 : edit.index.val < row + 1 := Nat.lt_succ_of_lt hgt
        simp only [hbh, hgt, hgt1, and_self, ↓reduceIte]
        omega
      · simp only [hbh, false_and, ↓reduceIte, Nat.add_assoc]
    have hboundsNext : HoistRowInBounds before h edit.index b.val (row + 1) :=
      ⟨⟨blkS, hblkS, Nat.succ_le_of_lt hrowS⟩, fun hbh => Nat.lt_succ_of_lt (hnotHeaderPrefix hbh)⟩
    exact hoistStateRel_of_phase edit inFail b (row + 1) hboundsNext hfailReach hnoShiftFail hmeta' hproc' hpcS' hpcT' hvals'
  · intro exc procS procT tr hproc'
    cases hfbS : pbS.failBlock <;> cases hfbT : pbT.failBlock <;> rw [hfbS, hfbT] at hfailTarget
    · -- `none, none`: unwind both stacks via `unwind_empty_handlers` + `hoistContRel_handlers_empty`!
      intro hstepS
      have ⟨hshS, hshT⟩ := hoistContRel_handlers_empty hmeta.2.1
      have hraiseS : step runtime source s = .done (tr ++ [.evExit exc]) (.exited exc) := by
        rw [hstepS]
        simp only [State.raise, unwind_empty_handlers procS exc s.frame s.stack hmeta.2.2.1 hshS,
          TracedStep.prepend]
      have hraiseT : (({ t with process := procT } : State World).raise exc).prepend tr =
          .done (tr ++ [.evExit exc]) (.exited exc) := by
        simp only [State.raise, unwind_empty_handlers procT exc t.frame t.stack hmeta.2.2.2.1 hshT,
          TracedStep.prepend]
      rw [hraiseT]
      exact ⟨[], tr ++ [.evExit exc], s, .refl s, hraiseS, rfl⟩
    · exact False.elim hfailTarget
    · exact False.elim hfailTarget
    · rename_i pS pT
      obtain ⟨fb, ⟨failBlk, hfailBlkAt⟩, hfbNeH, hfbReach, rfl, rfl⟩ := hfailTarget
      have hmeta' : HoistFrameMeta edit baseBefore baseAfter entryBlkS.params.val entryBlkT.params.val extLayout
          (startFailureState runtime { s with process := procS } (CoreToFullSsa.blockPc before baseBefore fb.val))
          (startFailureState runtime { t with process := procT } (CoreToFullSsa.blockPc after baseAfter fb.val)) :=
        hoistFrameMeta_startFailureState runtime hmeta
      have hproc'' : SameProcess
          (startFailureState runtime { s with process := procS } (CoreToFullSsa.blockPc before baseBefore fb.val)).process
          (startFailureState runtime { t with process := procT } (CoreToFullSsa.blockPc after baseAfter fb.val)).process :=
        sameProcess_startFailureState runtime hproc'
      have hpcS' : (startFailureState runtime { s with process := procS }
          (CoreToFullSsa.blockPc before baseBefore fb.val)).frame.point.pc =
          CoreToFullSsa.blockPc before baseBefore fb.val + 0 := by
        rw [startFailureState_pc, Nat.add_zero]
      have hpcT' : (startFailureState runtime { t with process := procT }
          (CoreToFullSsa.blockPc after baseAfter fb.val)).frame.point.pc =
          CoreToFullSsa.blockPc after baseAfter fb.val +
            (if fb.val = h.val ∧ edit.index.val < 0 then 0 - 1 else 0) := by
        rw [startFailureState_pc]
        simp
      have hvals' : ValuesExcept edit.rest (HoistExemptBy before edit inFail)
          entryBlkS.params.val entryBlkT.params.val
          (startFailureState runtime { s with process := procS }
            (CoreToFullSsa.blockPc before baseBefore fb.val)).frame.regs
          (startFailureState runtime { t with process := procT }
            (CoreToFullSsa.blockPc after baseAfter fb.val)).frame.regs := by
        rw [startFailureState_regs, startFailureState_regs]
        exact hvals
      have hboundsFail : HoistRowInBounds before h edit.index fb.val 0 :=
        ⟨⟨failBlk, hfailBlkAt, Nat.zero_le _⟩, fun hEq => absurd hEq hfbNeH⟩
      exact hoistStateRel_of_phase edit inFail fb 0 hboundsFail hfbReach (fun _ => hfbNeH) hmeta' hproc'' hpcS' hpcT' hvals'

/-- **Non-Tail Call Stack Push Preservation (`main` & `failureRegion`):**
Pushing a non-tail call continuation at `(b, row)` (resuming at `(b, row + 1)` with return
destinations `dsts`) produces `HoistContRel.inMain` (when `inFail = false`) or
`HoistContRel.inFailure` (when `inFail = true`) and preserves `List.Forall₂ HoistContRel`. -/
theorem hoistContRel_push_return {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h) (inFail : Bool)
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {extLayout : Relocation} {b : Usize} {row : Nat} {s t : State World}
    {dstS dstT : Nat} {wS wT : Option (List Nat)} {dsts : List ssa.ValId}
    (hfailReach : inFail = true → FailureReachable before h (UScalar.cast .Usize edit.fail) b)
    (hnoShiftFail : inFail = true → b.val ≠ h.val)
    (hblkRow : ∃ blk, before.blocks.val[b.val]? = some blk ∧ row < blk.instrs.val.length)
    (hnotHeaderPrefix : b.val = h.val → edit.index.val < row)
    (hmeta : HoistFrameMeta edit baseBefore baseAfter beforeEntry afterEntry extLayout s t)
    (hpcS : s.frame.point.pc = CoreToFullSsa.blockPc before baseBefore b.val + row)
    (hpcT : t.frame.point.pc = CoreToFullSsa.blockPc after baseAfter b.val +
      (if b.val = h.val ∧ edit.index.val < row then row - 1 else row))
    (hvals : ValuesExcept edit.rest (HoistExemptBy before edit inFail)
      beforeEntry afterEntry s.frame.regs t.frame.regs)
    (hdstS : wS.getD [dstS] = dsts.map (CoreToFullSsa.slot beforeEntry))
    (hdstT : wT.getD [dstT] = dsts.map (CoreToFullSsa.slot afterEntry))
    (hpres : ∀ d ∈ dsts, TablePreservesDstExcept edit.rest (HoistExemptBy before edit inFail) d) :
    List.Forall₂ (HoistContRel edit baseBefore baseAfter beforeEntry afterEntry extLayout)
      (⟨s.advance.frame, dstS, wS, none⟩ :: s.stack)
      (⟨t.advance.frame, dstT, wT, none⟩ :: t.stack) := by
  refine List.Forall₂.cons ?_ hmeta.2.1
  have hpcS' : s.advance.frame.point.pc = CoreToFullSsa.blockPc before baseBefore b.val + (row + 1) := by
    simp only [State.advance, State.atPc, hpcS, Nat.add_assoc]
  obtain ⟨blk, hblkAt, hrowLt⟩ := hblkRow
  cases inFail with
  | false =>
    have hpcT' : t.advance.frame.point.pc = CoreToFullSsa.blockPc after baseAfter b.val +
        (if b.val = h.val ∧ edit.index.val < row + 1 then row + 1 - 1 else row + 1) := by
      simp only [State.advance, State.atPc, hpcT]
      by_cases hbh : b.val = h.val
      · have hgt := hnotHeaderPrefix hbh
        have hgt1 : edit.index.val < row + 1 := Nat.lt_succ_of_lt hgt
        simp only [hbh, hgt, hgt1, and_self, ↓reduceIte]
        omega
      · simp only [hbh, false_and, ↓reduceIte, Nat.add_assoc]
    have hboundsNext : HoistRowInBounds before h edit.index b.val (row + 1) :=
      ⟨⟨blk, hblkAt, Nat.succ_le_of_lt hrowLt⟩, fun hbh => Nat.lt_succ_of_lt (hnotHeaderPrefix hbh)⟩
    exact HoistContRel.inMain b.val (row + 1) dsts hboundsNext hmeta.1 hmeta.2.2.2.2.2 hmeta.2.2.1 hmeta.2.2.2.1 hmeta.2.2.2.2.1
      hpcS' hpcT' hvals hdstS hdstT hpres rfl rfl
  | true =>
    have hne : b.val ≠ h.val := hnoShiftFail rfl
    have hpcT' : t.advance.frame.point.pc = CoreToFullSsa.blockPc after baseAfter b.val + (row + 1) := by
      simp only [State.advance, State.atPc, hpcT, hne, false_and, ↓reduceIte, Nat.add_assoc]
    exact HoistContRel.inFailure b (row + 1) dsts ⟨blk, hblkAt, Nat.succ_le_of_lt hrowLt⟩ (hfailReach rfl)
      hmeta.1 hmeta.2.2.2.2.2 hmeta.2.2.1 hmeta.2.2.2.1
      hmeta.2.2.2.2.1 hpcS' hpcT' hvals hdstS hdstT hpres rfl rfl

/-- **Direct `WholeFunctionSite.retainedControlInstr` Discharge (`main` & `failureRegion`):**
Uniformly discharges ANY retained non-tail `.control` instruction at `(b, row)`
(with `¬ (b = h ∧ row ≤ edit.index)`) in BOTH `main` (`inFail = false`) and `failureRegion`
(`inFail = true`), deriving `codeAt` on both sides via `codeAt_instr_of_function`. -/
theorem hoistStateRel_retainedControl_site {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (inFail : Bool)
    {baseBefore baseAfter : Nat} {localBefore localAfter : ssa.FuncId → Option Nat}
    {linkBefore linkAfter : CoreToFullSsa.Link} {extLayout : Relocation}
    {arrS arrT : Array Block} {entryBlkS entryBlkT blkS blkT : ssa.SsaBlock}
    {b : Usize} {row : Nat} {ins ins' : ssa.SsaInstr} {us : Specret.Values}
    {ctS ctT : Term} {s t : State World}
    (hfuncS : CoreToFullSsa.function before baseBefore localBefore linkBefore = some arrS)
    (hfuncT : CoreToFullSsa.function after baseAfter localAfter linkAfter = some arrT)
    (hplacedS : ∀ off (hoff : off < arrS.size), (source.blocks s.currentModule)[baseBefore + off]? = some (arrS[off]'hoff))
    (hplacedT : ∀ off (hoff : off < arrT.size), (target.blocks t.currentModule)[baseAfter + off]? = some (arrT[off]'hoff))
    (hentryS : before.blocks.val.head? = some entryBlkS)
    (hentryT : after.blocks.val.head? = some entryBlkT)
    (hblkS : before.blocks.val[b.val]? = some blkS)
    (hblkT : after.blocks.val[b.val]? = some blkT)
    (hrowS : row < blkS.instrs.val.length)
    (hrowT : (if b.val = h.val ∧ edit.index.val < row then row - 1 else row) < blkT.instrs.val.length)
    (hinsS : blkS.instrs.val[row]'hrowS = ins)
    (hinsT : blkT.instrs.val[if b.val = h.val ∧ edit.index.val < row then row - 1 else row]'hrowT = ins')
    (hnotHeaderPrefix : b.val = h.val → edit.index.val < row)
    (huses : opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us)
    (hsubst : opt.ir.instr_subst_uses ins edit.rest = ok ins')
    (hprojS : CoreToFullSsa.instr before baseBefore entryBlkS.params.val ins linkBefore = some (.control ctS))
    (hprojT : CoreToFullSsa.instr after baseAfter entryBlkT.params.val ins' linkAfter = some (.control ctT))
    (hpcS : s.frame.point.pc = CoreToFullSsa.blockPc before baseBefore b.val + row)
    (hpcT : t.frame.point.pc = CoreToFullSsa.blockPc after baseAfter b.val +
      (if b.val = h.val ∧ edit.index.val < row then row - 1 else row))
    (hvals : ValuesExcept edit.rest (HoistExemptBy before edit inFail)
      entryBlkS.params.val entryBlkT.params.val s.frame.regs t.frame.regs)
    (hexempt : ∀ u ∈ us.val, u ≠ edit.parameter → ¬ HoistExemptBy before edit inFail u)
    (hdirect : ∀ dsts callee args s1,
      ins = .CallDirect dsts callee args none →
      ins' = .CallDirect dsts callee { slice := s1 } none →
      DirectCallKeepManyCompat entryBlkS.params.val entryBlkT.params.val dsts.val args.val s1.val ctS ctT)
    (hcont : ControlInstrContinuations runtime source target entryBlkS.params.val entryBlkT.params.val
      ins ctS ctT
      (HoistStateRel edit baseBefore baseAfter entryBlkS.params.val entryBlkT.params.val extLayout) s t) :
    WholeFunctionSite runtime source target edit hsole
      (HoistStateRel edit baseBefore baseAfter entryBlkS.params.val entryBlkT.params.val extLayout) s t := by
  have hne : ¬ (b.val = h.val ∧ row = edit.index.val) := fun ⟨hbh, hri⟩ =>
    Nat.lt_irrefl _ (hri ▸ hnotHeaderPrefix hbh)
  have hcodeS : CoreToFullSsa.codeAt source s = some (.control ctS) := by
    rw [codeAt_instr_of_function hfuncS hplacedS hentryS hblkS hrowS hpcS, hinsS, hprojS]
  have hcodeT : CoreToFullSsa.codeAt target t = some (.control ctT) := by
    rw [codeAt_instr_of_function hfuncT hplacedT hentryT hblkT hrowT hpcT, hinsT, hprojT]
  exact WholeFunctionSite.retainedControlInstr hblkS (hinsS ▸ List.getElem?_eq_getElem hrowS) hne
    huses hsubst hprojS hprojT hcodeS hcodeT hvals hexempt hdirect hcont

/-- **Complete `Return` / `ReturnMany` Stack-Pop Discharge for `HoistStateRel`:**
Given `HoistFrameMeta` (`List.Forall₂ HoistContRel s.stack t.stack`) and `SameProcess s.process t.process`,
discharges `returnValues` across ALL 4 stack cases (`[]`, `HoistContRel.inMain`,
`HoistContRel.inFailure`, `HoistContRel.inExternal`) with ZERO external hypotheses! -/
theorem hoistStateRel_return_match {runtime : Runtime World} {source : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {extLayout : Relocation} {s t : State World} {vals : List FullVal}
    (hmeta : HoistFrameMeta edit baseBefore baseAfter beforeEntry afterEntry extLayout s t)
    (hproc : SameProcess s.process t.process)
    (hstepS : step runtime source s = returnValues s vals) :
    StrictMatchStep (step runtime source)
      (HoistStateRel edit baseBefore baseAfter beforeEntry afterEntry extLayout)
      s (returnValues t vals) := by
  have hst := hmeta.2.1
  cases hnilS : s.stack with
  | nil =>
    rw [hnilS] at hst
    cases hnilT : t.stack with
    | nil =>
      unfold returnValues
      rw [hnilT]
      cases vals with
      | nil => trivial
      | cons v vs =>
        cases vs with
        | nil =>
          have hdoneS : step runtime source s = .done [.evReturn v] (.returned v) := by
            rw [hstepS]; unfold returnValues; rw [hnilS]
          exact ⟨[], [.evReturn v], s, .refl s, hdoneS, rfl⟩
        | cons _ _ => trivial
    | cons _ _ => rw [hnilT] at hst; cases hst
  | cons cS restS =>
    rw [hnilS] at hst
    cases hconsT : t.stack with
    | nil => rw [hconsT] at hst; cases hst
    | cons cT restT =>
      rw [hconsT] at hst
      cases hst with
      | cons hhead htail =>
        unfold returnValues
        rw [hconsT]; dsimp only
        cases hhead with
        | inMain b row dsts hbounds hmod hmodSrc hhS hhT hcaught hpcS hpcT hvals hdstS hdstT hpres =>
          rw [hdstT, writeMany_eq_foldl]
          by_cases hlen : (dsts.map (CoreToFullSsa.slot afterEntry)).length = vals.length
          · simp only [hlen, ↓reduceIte]
            have hlenS : (dsts.map (CoreToFullSsa.slot beforeEntry)).length = vals.length := by
              simpa [List.length_map] using hlen
            let rS' := ((dsts.map (CoreToFullSsa.slot beforeEntry)).zip vals).foldl
              (fun r (d, v) => r.write d v) cS.frame.regs
            have hnextS : step runtime source s =
                .next [] ⟨{ cS.frame with regs := rS' }, restS, s.process⟩ := by
              rw [hstepS]; unfold returnValues; rw [hnilS]; dsimp only; rw [hdstS, writeMany_eq_foldl]
              simp only [hlenS, ↓reduceIte]; rfl
            refine StrictMatchStep.of_one_step hnextS rfl ?_
            exact HoistStateRel.main b row hbounds ⟨hmod, htail, hhS, hhT, hcaught, hmodSrc⟩ hproc hpcS hpcT
              (hvals.foldl_write dsts vals hpres)
          · simp only [hlen, ↓reduceIte]; trivial
        | inFailure b row dsts hblkRow hreach hmod hmodSrc hhS hhT hcaught hpcS hpcT hvals hdstS hdstT hpres =>
          rw [hdstT, writeMany_eq_foldl]
          by_cases hlen : (dsts.map (CoreToFullSsa.slot afterEntry)).length = vals.length
          · simp only [hlen, ↓reduceIte]
            have hlenS : (dsts.map (CoreToFullSsa.slot beforeEntry)).length = vals.length := by
              simpa [List.length_map] using hlen
            let rS' := ((dsts.map (CoreToFullSsa.slot beforeEntry)).zip vals).foldl
              (fun r (d, v) => r.write d v) cS.frame.regs
            have hnextS : step runtime source s =
                .next [] ⟨{ cS.frame with regs := rS' }, restS, s.process⟩ := by
              rw [hstepS]; unfold returnValues; rw [hnilS]; dsimp only; rw [hdstS, writeMany_eq_foldl]
              simp only [hlenS, ↓reduceIte]; rfl
            refine StrictMatchStep.of_one_step hnextS rfl ?_
            exact HoistStateRel.failureRegion b row hblkRow hreach ⟨hmod, htail, hhS, hhT, hcaught, hmodSrc⟩ hproc hpcS hpcT
              (hvals.foldl_write dsts vals hpres)
          · simp only [hlen, ↓reduceIte]; trivial
        | inExternal hca =>
          cases hwrT : cT.frame.regs.writeMany (cT.workerDsts.getD [cT.dst]) vals with
          | none => trivial
          | some rT' =>
            obtain ⟨rS', hwrS, hregs'⟩ :=
              hca.frame.regs.writeMany (extLayout.injective _ _) hca.destinations hwrT
            have hnextS : step runtime source s = .next [] ⟨{ cS.frame with regs := rS' }, restS, s.process⟩ := by
              rw [hstepS]; unfold returnValues; rw [hnilS]; dsimp only; rw [hwrS]
            refine StrictMatchStep.of_one_step hnextS rfl ?_
            exact HoistStateRel.external
              ⟨hca.frame.location, hregs', hca.frame.sourceHandlers, hca.frame.targetHandlers,
                hca.frame.sourceCaught, hca.frame.targetCaught⟩
              htail hproc

/-- **Complete Intra-Function Edge-Jump Transition (`Jump` / `Branch`) for `HoistStateRel`:**
Handles ALL intra-function successor edges from `main` (`inFail = false`) or `failureRegion`
(`inFail = true`):
- `dst ≠ h` in `main` → stays in `HoistStateRel.main dst.val 0`;
- `dst ≠ h` in `failureRegion` → stays in `HoistStateRel.failureRegion (UScalar.cast .Usize dst) 0`
  via `FailureReachable.next`;
- `dst = h` (context edge from either `main` or `failureRegion`) → enters
  `HoistStateRel.headerPrefix 0` via `hoistStateRel_contextEdge_step`! -/
theorem hoistStateRel_jump_step {runtime : Runtime World}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h) (inFail : Bool)
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {extLayout : Relocation} {b : Usize} {dst : ssa.BlockId} {dstBlkS : ssa.SsaBlock}
    {vals : List FullVal} {s t : State World}
    (hfailReach : inFail = true → FailureReachable before h (UScalar.cast .Usize edit.fail) b)
    (hdstBlk : before.blocks.val[dst.val]? = some dstBlkS)
    (hmeta : HoistFrameMeta edit baseBefore baseAfter beforeEntry afterEntry extLayout s t)
    (hproc : SameProcess s.process t.process)
    (hvals : ValuesExcept edit.rest (HoistExemptBy before edit inFail) beforeEntry afterEntry
      s.frame.regs t.frame.regs)
    (hlen : vals.length = dstBlkS.params.val.length)
    (hsuccEdge : inFail = true → (UScalar.cast .Usize dst : Usize) ≠ h →
      ∃ succ, opt.cfg.block_succs before b = ok succ ∧ dst ∈ succ.val)
    (hdstCast : (UScalar.cast .Usize dst : Usize).val = dst.val)
    (hnonHeader : dst.val ≠ h.val →
      ∀ d ∈ dstBlkS.params.val, TablePreservesDstExcept edit.rest (HoistExemptBy before edit inFail) d)
    (hheaderCase : dst.val = h.val →
      ∃ (addr : Nat) (hpidx : edit.position.val < dstBlkS.params.val.length),
        dstBlkS.params = edit.block.params ∧
        s.process.heap[addr]?.isSome = true ∧
        dstBlkS.params.val[edit.position.val]'hpidx = edit.parameter ∧
        (∀ j (hj : j < dstBlkS.params.val.length), edit.position.val < j →
          dstBlkS.params.val[j]'hj ≠ edit.parameter) ∧
        (∀ j (hj : j < dstBlkS.params.val.length), j ≠ edit.position.val →
          dstBlkS.params.val[j]'hj ≠ edit.parameter →
          TablePreservesDstExcept edit.rest (HoistExemptPrefix before edit) (dstBlkS.params.val[j]'hj)) ∧
        (∀ id, ¬ HoistExemptPrefix before edit id → edit.rest.val[id.val]?.getD id ≠ edit.parameter) ∧
        vals[edit.position.val]'(hlen.symm ▸ hpidx) = .matchCtx addr) :
    HoistStateRel edit baseBefore baseAfter beforeEntry afterEntry extLayout
      (startFailureState runtime
        (s.withRegs (((dstBlkS.params.val.map (CoreToFullSsa.slot beforeEntry)).zip vals).foldl
          (fun regs (slot, v) => regs.write slot v) s.frame.regs))
        (CoreToFullSsa.blockPc before baseBefore dst.val))
      (startFailureState runtime
        (t.withRegs (((dstBlkS.params.val.map (CoreToFullSsa.slot afterEntry)).zip vals).foldl
          (fun regs (slot, v) => regs.write slot v) t.frame.regs))
        (CoreToFullSsa.blockPc after baseAfter dst.val)) := by
  by_cases hdstH : dst.val = h.val
  · obtain ⟨addr, hpidx, hparams, hlive, hparamAt, hparamLast, hotherPres, hparamNotAliased, hctxAt⟩ :=
      hheaderCase hdstH
    have hhCast : (UScalar.cast .U32 h : ssa.BlockId).val = dst.val := by
      have hlt32 : h.val < 2 ^ 32 := hdstH ▸ dst.hBounds
      have hcast : (UScalar.cast .U32 h : U32).val = h.val := by
        have hv : (UScalar.cast .U32 h : U32).val = h.val % 2 ^ 32 := by
          change (BitVec.setWidth 32 h.bv).toNat = h.bv.toNat % 2 ^ 32
          exact BitVec.toNat_setWidth 32 h.bv
        rw [hv, Nat.mod_eq_of_lt hlt32]
      exact hcast.trans hdstH.symm
    have hstep := hoistStateRel_contextEdge_step (runtime := runtime) edit inFail hparams hmeta hproc
      hlive hvals hlen hpidx hparamAt hparamLast hotherPres hparamNotAliased hctxAt (hhCast.trans hdstH)
    simpa only [hhCast] using hstep
  · have hpres := hnonHeader hdstH
    let rS' := ((dstBlkS.params.val.map (CoreToFullSsa.slot beforeEntry)).zip vals).foldl
      (fun regs (slot, v) => regs.write slot v) s.frame.regs
    let rT' := ((dstBlkS.params.val.map (CoreToFullSsa.slot afterEntry)).zip vals).foldl
      (fun regs (slot, v) => regs.write slot v) t.frame.regs
    have hvals' : ValuesExcept edit.rest (HoistExemptBy before edit inFail) beforeEntry afterEntry rS' rT' :=
      hvals.foldl_write dstBlkS.params.val vals hpres
    have hmeta' := hoistFrameMeta_startFailureState runtime
      (pcS := CoreToFullSsa.blockPc before baseBefore dst.val)
      (pcT := CoreToFullSsa.blockPc after baseAfter dst.val)
      (hmeta.withRegs (rS := rS') (rT := rT'))
    have hproc' := sameProcess_startFailureState runtime
      (s := s.withRegs rS') (t := t.withRegs rT')
      (pcS := CoreToFullSsa.blockPc before baseBefore dst.val)
      (pcT := CoreToFullSsa.blockPc after baseAfter dst.val)
      hproc
    have hpcS' : (startFailureState runtime (s.withRegs rS')
        (CoreToFullSsa.blockPc before baseBefore dst.val)).frame.point.pc =
        CoreToFullSsa.blockPc before baseBefore dst.val + 0 := by
      rw [startFailureState_pc, Nat.add_zero]
    have hpcT' : (startFailureState runtime (t.withRegs rT')
        (CoreToFullSsa.blockPc after baseAfter dst.val)).frame.point.pc =
        CoreToFullSsa.blockPc after baseAfter dst.val +
          (if dst.val = h.val ∧ edit.index.val < 0 then 0 - 1 else 0) := by
      rw [startFailureState_pc]; simp
    have hvals'' : ValuesExcept edit.rest (HoistExemptBy before edit inFail) beforeEntry afterEntry
        (startFailureState runtime (s.withRegs rS') (CoreToFullSsa.blockPc before baseBefore dst.val)).frame.regs
        (startFailureState runtime (t.withRegs rT') (CoreToFullSsa.blockPc after baseAfter dst.val)).frame.regs := by
      rw [startFailureState_regs, startFailureState_regs]
      exact hvals'
    have hneU : (UScalar.cast .Usize dst : Usize) ≠ h := fun heq =>
      hdstH (hdstCast.symm.trans (congrArg UScalar.val heq))
    have hboundsDst : HoistRowInBounds before h edit.index (UScalar.cast .Usize dst : Usize).val 0 :=
      ⟨⟨dstBlkS, hdstCast.symm ▸ hdstBlk, Nat.zero_le _⟩, fun hEq => absurd (hdstCast.symm.trans hEq) hdstH⟩
    refine hoistStateRel_of_phase edit inFail (UScalar.cast .Usize dst) 0 hboundsDst ?_ ?_ hmeta' hproc'
      (by rwa [hdstCast]) (by rwa [hdstCast]) hvals''
    · intro htr
      obtain ⟨succ, hsucc, hmem⟩ := hsuccEdge htr hneU
      exact FailureReachable.next (hfailReach htr) hsucc hmem hneU
    · intro _; rwa [hdstCast]

/-- **Unified `WholeFunctionSite.retainedTerm` Discharge (`main` & `failureRegion`):**
Automatically discharges `codeAt`, `Return`/`ReturnMany` (via `hoistStateRel_return_match`), and
all intra-function `Jump`/`Branch` edges (via `hoistStateRel_jump_step`, covering both
`main` and `FailureReachable` failure regions!), leaving only tail-call entry obligations. -/
theorem hoistStateRel_retainedTerm_site {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (inFail : Bool)
    {baseBefore baseAfter : Nat} {localBefore localAfter : ssa.FuncId → Option Nat}
    {linkBefore linkAfter : CoreToFullSsa.Link} {extLayout : Relocation}
    {arrS arrT : Array Block} {entryBlkS entryBlkT blkS blkT : ssa.SsaBlock}
    {b : Usize} {tm' : ssa.SsaTerm} {us : Specret.Values} {ftS ftT : Term}
    {s t : State World}
    (hfailReach : inFail = true → FailureReachable before h (UScalar.cast .Usize edit.fail) b)
    (hfuncS : CoreToFullSsa.function before baseBefore localBefore linkBefore = some arrS)
    (hfuncT : CoreToFullSsa.function after baseAfter localAfter linkAfter = some arrT)
    (hplacedS : ∀ off (hoff : off < arrS.size), (source.blocks s.currentModule)[baseBefore + off]? = some (arrS[off]'hoff))
    (hplacedT : ∀ off (hoff : off < arrT.size), (target.blocks t.currentModule)[baseAfter + off]? = some (arrT[off]'hoff))
    (hentryS : before.blocks.val.head? = some entryBlkS)
    (hentryT : after.blocks.val.head? = some entryBlkT)
    (hblkS : before.blocks.val[b.val]? = some blkS)
    (hblkT : after.blocks.val[b.val]? = some blkT)
    (htmT : blkT.term = tm')
    (huses : opt.ir.term_uses blkS.term (alloc.vec.Vec.new ssa.ValId) = ok us)
    (hsubst : opt.ir.term_subst_uses blkS.term edit.rest = ok tm')
    (hprojS : CoreToFullSsa.term before baseBefore entryBlkS.params.val localBefore blkS.term linkBefore = some ftS)
    (hprojT : CoreToFullSsa.term after baseAfter entryBlkT.params.val localAfter tm' linkAfter = some ftT)
    (hmeta : HoistFrameMeta edit baseBefore baseAfter entryBlkS.params.val entryBlkT.params.val extLayout s t)
    (hproc : SameProcess s.process t.process)
    (hpcS : s.frame.point.pc = CoreToFullSsa.blockPc before baseBefore b.val + blkS.instrs.val.length)
    (hpcT : t.frame.point.pc = CoreToFullSsa.blockPc after baseAfter b.val + blkT.instrs.val.length)
    (hvals : ValuesExcept edit.rest (HoistExemptBy before edit inFail)
      entryBlkS.params.val entryBlkT.params.val s.frame.regs t.frame.regs)
    (hexempt : ∀ u ∈ us.val, u ≠ edit.parameter → ¬ HoistExemptBy before edit inFail u)
    (hparam0 : (Operand.param 0).read s.frame.regs = (Operand.param 0).read t.frame.regs)
    (hblkParams : ∀ (dst : ssa.BlockId) (dstBlkS : ssa.SsaBlock),
      before.blocks.val[dst.val]? = some dstBlkS →
      ∃ dstBlkT, after.blocks.val[dst.val]? = some dstBlkT ∧ dstBlkT.params = dstBlkS.params)
    (hdirect : ∀ callee args s1,
      blkS.term = .TailCallDirect callee args →
      tm' = .TailCallDirect callee { slice := s1 } →
      DirectCallCompat entryBlkS.params.val entryBlkT.params.val args.val s1.val ftS ftT)
    (hjumpData : ∀ (dst : ssa.BlockId) (args : List ssa.ValId) (dstBlkS : ssa.SsaBlock) (vals : List FullVal),
      TermJumpEdge blkS.term dst args →
      before.blocks.val[dst.val]? = some dstBlkS →
      (hlen : vals.length = dstBlkS.params.val.length) →
      (args.map (CoreToFullSsa.operand entryBlkS.params.val)).mapM (Operand.read s.frame.regs) = some vals →
      (inFail = true → (UScalar.cast .Usize dst : Usize) ≠ h →
        ∃ succ, opt.cfg.block_succs before b = ok succ ∧ dst ∈ succ.val) ∧
      (UScalar.cast .Usize dst : Usize).val = dst.val ∧
      (dst.val ≠ h.val →
        ∀ d ∈ dstBlkS.params.val, TablePreservesDstExcept edit.rest (HoistExemptBy before edit inFail) d) ∧
      (dst.val = h.val →
        ∃ (addr : Nat) (hpidx : edit.position.val < dstBlkS.params.val.length),
          dstBlkS.params = edit.block.params ∧
          s.process.heap[addr]?.isSome = true ∧
          dstBlkS.params.val[edit.position.val]'hpidx = edit.parameter ∧
          (∀ j (hj : j < dstBlkS.params.val.length), edit.position.val < j →
            dstBlkS.params.val[j]'hj ≠ edit.parameter) ∧
          (∀ j (hj : j < dstBlkS.params.val.length), j ≠ edit.position.val →
            dstBlkS.params.val[j]'hj ≠ edit.parameter →
            TablePreservesDstExcept edit.rest (HoistExemptPrefix before edit) (dstBlkS.params.val[j]'hj)) ∧
          (∀ id, ¬ HoistExemptPrefix before edit id → edit.rest.val[id.val]?.getD id ≠ edit.parameter) ∧
          vals[edit.position.val]'(hlen.symm ▸ hpidx) = .matchCtx addr))
    (honCallLocal : ∀ (pcS pcT : Nat) (vals : List FullVal),
      ((∃ argsS argsT, ftS = .callDirect pcS argsS .tail ∧ ftT = .callDirect pcT argsT .tail) ∨
       (∃ params argsS argsT, ftS = .callWorker pcS params argsS .tail ∧ ftT = .callWorker pcT params argsT .tail)) →
      step runtime source s = callLocal runtime s pcS vals .tail →
      StrictMatchStep (step runtime source)
        (HoistStateRel edit baseBefore baseAfter entryBlkS.params.val entryBlkT.params.val extLayout)
        s (callLocal runtime t pcT vals .tail))
    (honCallExt : ∀ (modAtom funAtom : Nat) (vals : List FullVal),
      step runtime source s = callExt runtime source.exports source.funs s modAtom funAtom vals .tail →
      StrictMatchStep (step runtime source)
        (HoistStateRel edit baseBefore baseAfter entryBlkS.params.val entryBlkT.params.val extLayout)
        s (callExt runtime target.exports target.funs t modAtom funAtom vals .tail))
    (honCallFun : ∀ (fv : FullVal) (vals : List FullVal),
      step runtime source s = callFun runtime source.exports source.funs s fv vals .tail →
      StrictMatchStep (step runtime source)
        (HoistStateRel edit baseBefore baseAfter entryBlkS.params.val entryBlkT.params.val extLayout)
        s (callFun runtime target.exports target.funs t fv vals .tail))
    (honCallApply : ∀ (mv fv : FullVal) (vals : List FullVal),
      step runtime source s = apply runtime source.exports source.funs s mv fv vals .tail →
      StrictMatchStep (step runtime source)
        (HoistStateRel edit baseBefore baseAfter entryBlkS.params.val entryBlkT.params.val extLayout)
        s (apply runtime target.exports target.funs t mv fv vals .tail)) :
    WholeFunctionSite runtime source target edit hsole
      (HoistStateRel edit baseBefore baseAfter entryBlkS.params.val entryBlkT.params.val extLayout) s t := by
  have hcodeS : CoreToFullSsa.codeAt source s = some (.control ftS) := by
    rw [codeAt_term_of_function hfuncS hplacedS hentryS hblkS hpcS, hprojS]; rfl
  have hcodeT : CoreToFullSsa.codeAt target t = some (.control ftT) := by
    rw [codeAt_term_of_function hfuncT hplacedT hentryT hblkT hpcT, htmT, hprojT]; rfl
  refine WholeFunctionSite.retainedTerm hblkS huses hsubst hprojS hprojT hcodeS hcodeT
    hvals hexempt hparam0 hblkParams hdirect ?_
  refine ⟨?_, ?_, ?_, honCallLocal, honCallExt, honCallFun, honCallApply⟩
  · intro vals hretS
    exact hoistStateRel_return_match edit hmeta hproc hretS
  · intro v hretS
    exact hoistStateRel_return_match edit hmeta hproc hretS
  · intro dst args dstBlkS vals hedge hdstBlk hlen hreadArgs
    obtain ⟨hsuccEdge, hdstCast, hnonHeader, hheaderCase⟩ :=
      hjumpData dst args dstBlkS vals hedge hdstBlk hlen hreadArgs
    exact hoistStateRel_jump_step edit inFail hfailReach hdstBlk hmeta hproc hvals hlen
      hsuccEdge hdstCast hnonHeader hheaderCase

/-- **Direct `WholeFunctionSite.hoistedJump` Discharge (`predHoisted inFail → headerPrefix 0`):**
Consumes the target-side operand read evidence `hreadT` forwarded by `WholeFunctionSite.hoistedJump`
together with `predHoisted`'s `hnm : (operand afterEntry nm).read t.frame.regs = some (.matchCtx addr)`
to derive `valsT[edit.position] = .matchCtx addr` and transition cleanly into
`HoistStateRel.headerPrefix 0`! -/
theorem hoistStateRel_hoistedJump_site {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (inFail : Bool)
    {baseBefore baseAfter : Nat} {localBefore localAfter : ssa.FuncId → Option Nat}
    {linkBefore linkAfter : CoreToFullSsa.Link} {extLayout : Relocation}
    {arrS arrT : Array Block} {entryBlkS entryBlkT blkS blkT hdrBlkS hdrBlkT : ssa.SsaBlock}
    {pred : Nat} {args argsRewritten : Specret.Values} {origArg nm : ssa.ValId}
    {pending : Option BitSlice} {origVal : FullVal} {addr : Nat}
    {tm' : ssa.SsaTerm} {us : Specret.Values} {ftS ftT : Term} {s t : State World}
    (hfuncS : CoreToFullSsa.function before baseBefore localBefore linkBefore = some arrS)
    (hfuncT : CoreToFullSsa.function after baseAfter localAfter linkAfter = some arrT)
    (hplacedS : ∀ off (hoff : off < arrS.size), (source.blocks s.currentModule)[baseBefore + off]? = some (arrS[off]'hoff))
    (hplacedT : ∀ off (hoff : off < arrT.size), (target.blocks t.currentModule)[baseAfter + off]? = some (arrT[off]'hoff))
    (hentryS : before.blocks.val.head? = some entryBlkS)
    (hentryT : after.blocks.val.head? = some entryBlkT)
    (hblkS : before.blocks.val[pred]? = some blkS)
    (hblkT : after.blocks.val[pred]? = some blkT)
    (htermS : blkS.term = .Jump (UScalar.cast .U32 h) args)
    (htermT : blkT.term = tm')
    (huses : opt.ir.term_uses blkS.term (alloc.vec.Vec.new ssa.ValId) = ok us)
    (hlenRew : argsRewritten.val.length = args.val.length)
    (hotherRew : ∀ j, j ≠ edit.position.val → argsRewritten.val[j]? = args.val[j]?)
    (hpidxLt : edit.position.val < args.val.length)
    (horigAt : args.val[edit.position.val]? = some origArg)
    (hnmAt : argsRewritten.val[edit.position.val]? = some nm)
    (hnmRest : edit.rest.val[nm.val]?.getD nm = nm)
    (horigRead : (CoreToFullSsa.operand entryBlkS.params.val origArg).read s.frame.regs = some origVal)
    (hsubst : opt.ir.term_subst_uses (.Jump (UScalar.cast .U32 h) argsRewritten) edit.rest = ok tm')
    (hprojS : CoreToFullSsa.term before baseBefore entryBlkS.params.val localBefore blkS.term linkBefore = some ftS)
    (hprojT : CoreToFullSsa.term after baseAfter entryBlkT.params.val localAfter tm' linkAfter = some ftT)
    (hhdrS : before.blocks.val[(UScalar.cast .U32 h : ssa.BlockId).val]? = some hdrBlkS)
    (hhdrT : after.blocks.val[(UScalar.cast .U32 h : ssa.BlockId).val]? = some hdrBlkT)
    (hparamsEq : hdrBlkT.params = hdrBlkS.params)
    (hhdrParams : hdrBlkS.params = edit.block.params)
    (hmeta : HoistFrameMeta edit baseBefore baseAfter entryBlkS.params.val entryBlkT.params.val extLayout s t)
    (hproc : HoistProcessRel pending s.process t.process)
    (hst : StartedUpToReds s.process origVal addr t.process)
    (hpcS : s.frame.point.pc = CoreToFullSsa.blockPc before baseBefore pred + blkS.instrs.val.length)
    (hpcT : t.frame.point.pc = CoreToFullSsa.blockPc after baseAfter pred + blkT.instrs.val.length)
    (hvals : ValuesExcept edit.rest (HoistExemptBy before edit inFail)
      entryBlkS.params.val entryBlkT.params.val s.frame.regs t.frame.regs)
    (hnm : (CoreToFullSsa.operand entryBlkT.params.val nm).read t.frame.regs = some (.matchCtx addr))
    (hexempt : ∀ u ∈ us.val, u ≠ edit.parameter → ¬ HoistExemptBy before edit inFail u)
    (hpidxHdr : edit.position.val < hdrBlkS.params.val.length)
    (hparamAt : hdrBlkS.params.val[edit.position.val]'hpidxHdr = edit.parameter)
    (hparamLast : ∀ j (hj : j < hdrBlkS.params.val.length), edit.position.val < j →
      hdrBlkS.params.val[j]'hj ≠ edit.parameter)
    (hotherPres : ∀ j (hj : j < hdrBlkS.params.val.length), j ≠ edit.position.val →
      hdrBlkS.params.val[j]'hj ≠ edit.parameter →
      TablePreservesDstExcept edit.rest (HoistExemptPrefix before edit) (hdrBlkS.params.val[j]'hj))
    (hparamNotAliased : ∀ id, ¬ HoistExemptPrefix before edit id →
      edit.rest.val[id.val]?.getD id ≠ edit.parameter)
    (hhCast : (UScalar.cast .U32 h : ssa.BlockId).val = h.val) :
    WholeFunctionSite runtime source target edit hsole
      (HoistStateRel edit baseBefore baseAfter entryBlkS.params.val entryBlkT.params.val extLayout) s t := by
  have hcodeS : CoreToFullSsa.codeAt source s = some (.control ftS) := by
    rw [codeAt_term_of_function hfuncS hplacedS hentryS hblkS hpcS, hprojS]; rfl
  have hcodeT : CoreToFullSsa.codeAt target t = some (.control ftT) := by
    rw [codeAt_term_of_function hfuncT hplacedT hentryT hblkT hpcT, htermT, hprojT]; rfl
  refine WholeFunctionSite.hoistedJump hblkS htermS huses hlenRew hotherRew hpidxLt horigAt
    horigRead hsubst hprojS hprojT hcodeS hcodeT hhdrS hhdrT hparamsEq hvals hexempt ?_
  intro valsT hvalsLen hreadT
  have hpidxRew : edit.position.val < argsRewritten.val.length := hlenRew.symm ▸ hpidxLt
  have hnmEq : argsRewritten.val[edit.position.val]'hpidxRew = nm :=
    Option.some.inj ((List.getElem?_eq_getElem hpidxRew).symm.trans hnmAt)
  have hposMapLt : edit.position.val <
      ((argsRewritten.val.map fun id => edit.rest.val[id.val]?.getD id).map
        (CoreToFullSsa.operand entryBlkT.params.val)).length := by
    simp [hpidxRew]
  have hvalAt : (Operand.read t.frame.regs
      (((argsRewritten.val.map fun id => edit.rest.val[id.val]?.getD id).map
        (CoreToFullSsa.operand entryBlkT.params.val))[edit.position.val]'hposMapLt)) =
      some (valsT[edit.position.val]'(hvalsLen.symm ▸ hpidxHdr)) :=
    list_mapM_getElem _ (Operand.read t.frame.regs) valsT edit.position.val hreadT hposMapLt
      (hvalsLen.symm ▸ hpidxHdr)
  simp only [List.getElem_map, hnmEq, hnmRest] at hvalAt
  have hctxAt : valsT[edit.position.val]'(hvalsLen.symm ▸ hpidxHdr) = .matchCtx addr :=
    Option.some.inj (hvalAt.symm.trans hnm)
  exact hoistStateRel_hoistedJump_step edit inFail hhdrParams hmeta hproc hst hvals hvalsLen
    hpidxHdr hparamAt hparamLast hotherPres hparamNotAliased hctxAt hhCast

end BeamcProofs.Opt.Extracted.Bsm
