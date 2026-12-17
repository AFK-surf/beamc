import BeamcProofs.Opt.Extracted.SroaPhisProduction
import BeamcProofs.Opt.Extracted.SroaPhisBinding
import BeamcProofs.Opt.Extracted.SroaSimulation
import BeamcProofs.Opt.Extracted.UnboxRefinement

namespace BeamcProofs.Opt.Extracted.SroaPhis

open Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open ForwardRewrite ProgramSimulation
open InstDceFull (readArguments writeArguments)

variable {World : Type}

/-- A selected arm binds a tuple to the original phi and the ordered
components to the new phis. The corresponding continuation only needs
agreement after the projected edges have committed their bindings. -/
structure PhiEdge (runtime : Runtime World) (source target : Program)
    {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts}
    (edit : Round fi p q facts next) (related : State World → State World → Prop) (s t : State World) where
  dest : ssa.BlockId
  destination : dest.val = edit.block.val
  entered : ssa.SsaBlock
  enteredAt : edit.result.blocks.val[dest.val]? = some entered
  updatedParameters : entered.params = edit.parameters
  sourceBase : Nat
  targetBase : Nat
  sourceEntry : List ssa.ValId
  targetEntry : List ssa.ValId
  sourceArgs : List ssa.ValId
  targetArgs : List ssa.ValId
  sourceYes : Edge
  sourceNo : Edge
  targetYes : Edge
  targetNo : Edge
  choose : Bool
  sourceCondition : Operand
  targetCondition : Operand
  sourceEdge : CoreToFullSsa.edge edit.source sourceBase sourceEntry dest sourceArgs =
    some (if choose then sourceYes else sourceNo)
  targetEdge : CoreToFullSsa.edge edit.result targetBase targetEntry dest targetArgs =
    some (if choose then targetYes else targetNo)
  sourceCode : CoreToFullSsa.codeAt source s = some (.control (.condBr sourceCondition sourceYes sourceNo))
  targetCode : CoreToFullSsa.codeAt target t = some (.control (.condBr targetCondition targetYes targetNo))
  sourceChoice : sourceCondition.read s.frame.regs = some (.bool choose)
  targetChoice : targetCondition.read t.frame.regs = some (.bool choose)
  sourceBindings : List (Nat × FullVal)
  targetBindings : List (Nat × FullVal)
  sourceRead : readArguments s.frame.regs (if choose then sourceYes else sourceNo).arguments = some sourceBindings
  targetRead : readArguments t.frame.regs (if choose then targetYes else targetNo).arguments = some targetBindings
  elements : List FullVal
  bindings : SplitBinding sourceBindings targetBindings edit.position.val elements
  scalarSlots : bindings.scalarSlots = edit.fresh.val.map (CoreToFullSsa.slot targetEntry)
  landed :
    (∀ (index : Nat) phi value, edit.fresh.val[index]? = some phi → elements[index]? = some value →
      (writeArguments t.frame.regs targetBindings) (CoreToFullSsa.slot targetEntry phi) = some value) →
    related (Unbox.edgeState runtime s (if choose then sourceYes else sourceNo) sourceBindings)
      (Unbox.edgeState runtime t (if choose then targetYes else targetNo) targetBindings)

theorem PhiEdge.matches {runtime : Runtime World} {source target : Program}
    {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {edit : Round fi p q facts next}
    {related : State World → State World → Prop} {s t : State World}
    (site : PhiEdge runtime source target edit related s t) :
    MatchStep (step runtime source) related s (step runtime target t) := by
  apply Unbox.match_edges site.sourceCode site.targetCode site.sourceChoice site.targetChoice site.sourceRead site.targetRead
  apply site.landed
  intro i phi value found selected
  apply site.bindings.scalar_read _ ?_ selected
  rw [site.scalarSlots, List.getElem?_map, found]
  rfl

/-- At a removed projection, the original FullSsa instruction returns
the value already bound to the corresponding fresh parameter. -/
structure RemovedRead (runtime : Runtime World) (source target : Program)
    {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts}
    (edit : Round fi p q facts next) (related : State World → State World → Prop) (s t : State World) where
  dst : ssa.ValId
  index : U32
  placement : Unbox.InstructionAt p edit.source source s (.TupleGet dst edit.tuple index)
  fresh : ssa.ValId
  selectedPhi : edit.fresh.val[index.val]? = some fresh
  targetEntry : List ssa.ValId
  elements : List FullVal
  value : FullVal
  selectedValue : elements[index.val]? = some value
  original : (CoreToFullSsa.operand placement.entry edit.tuple).read s.frame.regs = some (.tuple elements)
  forwarded : t.frame.regs (CoreToFullSsa.slot targetEntry fresh) = some value
  continuation : MatchStep (step runtime source) related
    (s.advance.withRegs (s.frame.regs.write (CoreToFullSsa.slot placement.entry dst) value)) (step runtime target t)

theorem RemovedRead.matches {runtime : Runtime World} {source target : Program}
    {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {edit : Round fi p q facts next}
    {related : State World → State World → Prop} {s t : State World}
    (site : RemovedRead runtime source target edit related s t) :
    MatchStep (step runtime source) related s (step runtime target t) := by
  have code : CoreToFullSsa.codeAt source s =
      some (.prim ⟨.tupleGet site.index.val, [CoreToFullSsa.operand site.placement.entry edit.tuple],
        [CoreToFullSsa.slot site.placement.entry site.dst], none⟩) := site.placement.projection
  have projected := Sroa.projection_step (runtime := runtime) (t := t)
    code site.original site.selectedValue site.forwarded
  exact MatchStep.prepend_silent (.next projected.1 (.refl _)) site.continuation

inductive Site (runtime : Runtime World) (source target : Program)
    {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts}
    (edit : Round fi p q facts next) (related : State World → State World → Prop) (s t : State World) : Prop where
  | edge : PhiEdge runtime source target edit related s t → Site runtime source target edit related s t
  | projection : RemovedRead runtime source target edit related s t → Site runtime source target edit related s t
  | retained : MatchStep (step runtime source) related s (step runtime target t) →
      Site runtime source target edit related s t

structure Linked (runtime : Runtime World) (source target : Program) (s₀ t₀ : State World)
    {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} (edit : Round fi p q facts next) where
  external : Exports
  sourceProjection : CoreToFullSsa.program (funIndex := none) p external = some source
  targetProjection : CoreToFullSsa.program (funIndex := none) q external = some target
  related : State World → State World → Prop
  start : related s₀ t₀
  sites : ∀ s t, PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t →
    related s t → Site runtime source target edit related s t

theorem Linked.refines {runtime : Runtime World} {source target : Program} {s₀ t₀ : State World}
    {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {edit : Round fi p q facts next}
    (link : Linked runtime source target s₀ t₀ edit) : Refines runtime source target s₀ t₀ := by
  have matching (s t) (reached : PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t)
      (related : link.related s t) : MatchStep (step runtime source) link.related s (step runtime target t) := by
    cases link.sites s t reached related with
    | edge site => exact site.matches
    | projection site => exact site.matches
    | retained matching => exact matching
  exact ⟨observable_trace_refines_paired runtime source target link.related s₀ t₀ link.start matching,
    fun _ _ _ done => NativeTco.matched_final_run matching ⟨[], [], .refl _, .refl _, rfl⟩ link.start done⟩

/-- FullSsa refinement for the extracted phi pass on the fragment
accepted by the bridge. Each actual round needs a reachable-site link.
This link relates incoming runtime tuples to their scalar elements and
relates the operands of retained instructions after substitution. -/
theorem semantic_refinement (runtime : Runtime World) {fi : Usize} {p q : ssa.SsaProgram}
    {facts next : opt.facts.Facts} {count : U32}
    (run : opt.sroa.sroa_phis p fi facts = ok (count, q, next))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (links : ∀ {before after : ssa.SsaProgram} {known updated : opt.facts.Facts}
      (edit : Round fi before after known updated),
      Nonempty (Linked runtime (program before) (program after) (initial before) (initial after) edit)) :
    Refines runtime (program p) (program q) (initial p) (initial q) := by
  have history := production run
  clear run
  induction history with
  | start => exact ⟨fun _ trace => trace, fun fuel events _ done => ⟨fuel, events, done, rfl⟩⟩
  | append _ edit _ prior =>
    obtain ⟨link⟩ := links edit
    exact prior.trans link.refines

end BeamcProofs.Opt.Extracted.SroaPhis
