import BeamcProofs.Opt.Extracted.UnboxSimulation
import BeamcProofs.Opt.Extracted.UnboxShadows

namespace BeamcProofs.Opt.Extracted.Unbox

open Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open ProgramSimulation ForwardRewrite
open InstDceFull (readArguments)

variable {World : Type}

structure InstructionAt (p : ssa.SsaProgram) (f : ssa.SsaFunction)
    (program : Program) (state : State World) (instruction : ssa.SsaInstr) where
  block : ssa.SsaBlock
  row : Nat
  position : Nat
  base : Nat
  entry : List ssa.ValId
  blockAt : f.blocks.val[row]? = some block
  instructionAt : block.instrs.val[position]? = some instruction
  pc : state.frame.point.pc = CoreToFullSsa.blockPc f base row + position
  projection : CoreToFullSsa.codeAt program state = CoreToFullSsa.instr f base entry instruction (CoreToFullSsa.programLink (funIndex := none) p)

/-- Relate each selected source argument to the target's current shadow
value. Binding the corresponding phi arguments happens before the target
executes the reboxing rows in the destination. -/
structure EdgeSite (runtime : Runtime World) (source target : Program)
    (sourceFunction targetFunction : ssa.SsaFunction) (masks : Masks) (shadows : Specret.Values)
    (related : State World → State World → Prop) (s t : State World) where
  dest : ssa.BlockId
  mask : alloc.vec.Vec Bool
  maskAt : masks.val[dest.val]? = some mask
  oldArgs : Specret.Values
  newArgs : Specret.Values
  arguments : Arguments mask.deref shadows.deref oldArgs.deref oldArgs.val.length newArgs.val
  sourceBase : Nat
  targetBase : Nat
  sourceEntry : List ssa.ValId
  targetEntry : List ssa.ValId
  sourceCondition : Operand
  targetCondition : Operand
  choose : Bool
  sourceYes : Edge
  sourceNo : Edge
  targetYes : Edge
  targetNo : Edge
  sourceEdge : CoreToFullSsa.edge sourceFunction sourceBase sourceEntry dest oldArgs.val =
    some (if choose then sourceYes else sourceNo)
  targetEdge : CoreToFullSsa.edge targetFunction targetBase targetEntry dest newArgs.val =
    some (if choose then targetYes else targetNo)
  sourceCode : CoreToFullSsa.codeAt source s = some (.control (.condBr sourceCondition sourceYes sourceNo))
  targetCode : CoreToFullSsa.codeAt target t = some (.control (.condBr targetCondition targetYes targetNo))
  sourceChoice : sourceCondition.read s.frame.regs = some (.bool choose)
  targetChoice : targetCondition.read t.frame.regs = some (.bool choose)
  sourceBindings : List (Nat × FullVal)
  targetBindings : List (Nat × FullVal)
  sourceRead : readArguments s.frame.regs (if choose then sourceYes else sourceNo).arguments = some sourceBindings
  targetRead : readArguments t.frame.regs (if choose then targetYes else targetNo).arguments = some targetBindings
  values : List.Forall₂ (fun l r => ValueAgreement l.2 r.2) sourceBindings targetBindings
  continuation : related (edgeState runtime s (if choose then sourceYes else sourceNo) sourceBindings)
    (edgeState runtime t (if choose then targetYes else targetNo) targetBindings)

theorem EdgeSite.matches {runtime : Runtime World} {source target : Program}
    {sourceFunction targetFunction : ssa.SsaFunction} {masks : Masks} {shadow : Specret.Values}
    {related : State World → State World → Prop} {s t : State World}
    (site : EdgeSite runtime source target sourceFunction targetFunction masks shadow related s t) :
    MatchStep (step runtime source) related s (step runtime target t) :=
  match_edges site.sourceCode site.targetCode site.sourceChoice site.targetChoice site.sourceRead site.targetRead
    site.continuation

inductive Site (runtime : Runtime World) (source target : Program)
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    (edit : Rewrite p q fi facts next count) (related : State World → State World → Prop)
    (s t : State World) : Prop where
  | box {dsts args : Specret.Values} {boxed raw : ssa.ValId} {bits : UInt64}
      (placed : InstructionAt q { edit.grown with blocks := edit.remapped } target t (.Prim dsts .FloatBox args none)) :
      dsts.val = [boxed] → args.val = [raw] →
      (CoreToFullSsa.operand placed.entry raw).read t.frame.regs = some (.f64 bits) →
      related s (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot placed.entry boxed) (.floatBits bits))) →
      Site runtime source target edit related s t
  | literal {raw : ssa.ValId} {bits : U64}
      (placed : InstructionAt q { edit.grown with blocks := edit.remapped } target t (.ConstFloatBits raw bits)) :
      edit.grown.val_types.val[raw.val]? = some .F64 →
      related s (t.advance.withRegs
        (t.frame.regs.write (CoreToFullSsa.slot placed.entry raw) (.f64 (UInt64.ofNat bits.val)))) →
      Site runtime source target edit related s t
  | edge :
      EdgeSite runtime source target edit.original { edit.grown with blocks := edit.remapped } edit.masks
        edit.shadow related s t → Site runtime source target edit related s t
  | retained : MatchStep (step runtime source) related s (step runtime target t) →
      Site runtime source target edit related s t

theorem Site.matches {runtime : Runtime World} {source target : Program}
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    {edit : Rewrite p q fi facts next count} {related : State World → State World → Prop} {s t : State World}
    (site : Site runtime source target edit related s t) :
    MatchStep (step runtime source) related s (step runtime target t) := by
  cases site with
  | box placed dst arg read joined =>
    have code := placed.projection.trans (box_projection _ placed.base placed.entry _ dst arg)
    exact (float_box_step code read).matches joined
  | literal placed typed joined =>
    have code := placed.projection.trans (raw_literal_projection placed.base placed.entry _ _ typed)
    exact (float_literal_step _ code).matches joined
  | edge site => exact site.matches
  | retained matched => exact matched

structure Linked (runtime : Runtime World) (source target : Program) (s₀ t₀ : State World)
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    (edit : Rewrite p q fi facts next count) where
  external : Exports
  sourceProjection : CoreToFullSsa.program (funIndex := none) p external = some source
  targetProjection : CoreToFullSsa.program (funIndex := none) q external = some target
  related : State World → State World → Prop
  initial : related s₀ t₀
  sites : ∀ s t, PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t →
    related s t → Site runtime source target edit related s t

theorem Linked.refines {runtime : Runtime World} {source target : Program} {s₀ t₀ : State World}
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    {edit : Rewrite p q fi facts next count} (linked : Linked runtime source target s₀ t₀ edit) :
    Refines runtime source target s₀ t₀ := by
  have matching (s t) (reached : PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t)
      (same : linked.related s t) : MatchStep (step runtime source) linked.related s (step runtime target t) :=
    (linked.sites s t reached same).matches
  exact ⟨observable_trace_refines_paired runtime source target linked.related s₀ t₀ linked.initial matching,
    fun _ _ _ done => NativeTco.matched_final_run matching ⟨[], [], .refl _, .refl _, rfl⟩ linked.initial done⟩

/-- An installed block retains every original instruction in order.
This includes the existing machine float arithmetic rows and their side exits. -/
theorem Rewrite.retained_code {p q : ssa.SsaProgram} {fi : Usize}
    {facts next : opt.facts.Facts} {count : U32} (edit : Rewrite p q fi facts next count)
    {i : Nat} {row : ssa.SsaBlock} (original : edit.original.blocks.val[i]? = some row) :
    ∃ final, edit.remapped.val[i]? = some final ∧ List.Sublist row.instrs.val final.instrs.val := by
  have current := edit.current_blocks
  have inside := (List.getElem?_eq_some_iff.mp original).1
  obtain ⟨before, _, final, atBefore, _, atFinal, ⟨rewrite⟩, ⟨edge⟩⟩ :=
    edit.block_layout (by rw [current]; exact inside)
  rw [current, original] at atBefore
  cases Option.some.inj atBefore
  refine ⟨final, atFinal, ?_⟩
  rw [edge.code]
  simpa only [List.take_length] using rewrite.code.retains

/-- Refine finite language traces and terminate with the same result
after the extracted float-phi pass. Its link supplies the reachable
boxed/raw value invariant and correspondence for preserved instructions.
The reference projection supports float boxing and raw constants. Machine
float arithmetic and comparisons outside that projection are outside this
semantic statement. -/
theorem semantic_refinement (runtime : Runtime World) {p q : ssa.SsaProgram}
    {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    (run : opt.unbox.unbox_floats p fi facts = ok (count, q, next))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (link : ∀ edit : Rewrite p q fi facts next count,
      Nonempty (Linked runtime (program p) (program q) (initial p) (initial q) edit)) :
    Refines runtime (program p) (program q) (initial p) (initial q) := by
  rcases production run with ⟨_, rfl, _⟩ | changed
  · exact ⟨fun _ seen => seen, fun fuel events _ done => ⟨fuel, events, done, rfl⟩⟩
  · obtain ⟨edit⟩ := changed
    obtain ⟨linked⟩ := link edit
    exact linked.refines

end BeamcProofs.Opt.Extracted.Unbox
