import BeamcProofs.Opt.Extracted.UnboxScalarSimulation
import BeamcProofs.Opt.Extracted.UnboxScalarBridge

namespace BeamcProofs.Opt.Extracted.UnboxScalar

open Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open ProgramSimulation ForwardRewrite

variable {World : Type}

abbrev RewrittenFunction {p q : ssa.SsaProgram} {fi : Usize}
    {facts next : opt.facts.Facts} {count : U32} (edit : IntRewrite p q fi facts next count) : ssa.SsaFunction :=
  { edit.grown with blocks := edit.remapped }

inductive IntegerArgument : FullVal → FullVal → Prop where
  | unchanged (value : FullVal) : IntegerArgument value value
  | raw (value : Int64) : IntegerArgument (.int value.toInt) (.i64 value)

open InstDceFull (readArguments)

structure IntegerEdgeSite (runtime : Runtime World) (source target : Program)
    (sourceFunction targetFunction : ssa.SsaFunction) (masks : Unbox.Masks) (shadows : Specret.Values)
    (related : State World → State World → Prop) (s t : State World) where
  dest : ssa.BlockId
  mask : alloc.vec.Vec Bool
  maskAt : masks.val[dest.val]? = some mask
  oldArgs : Specret.Values
  newArgs : Specret.Values
  arguments : Unbox.Arguments mask.deref shadows.deref oldArgs.deref oldArgs.val.length newArgs.val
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
  values : List.Forall₂ (fun l r => IntegerArgument l.2 r.2) sourceBindings targetBindings
  continuation : related (Unbox.edgeState runtime s (if choose then sourceYes else sourceNo) sourceBindings)
    (Unbox.edgeState runtime t (if choose then targetYes else targetNo) targetBindings)

theorem IntegerEdgeSite.matches {runtime : Runtime World} {source target : Program}
    {sourceFunction targetFunction : ssa.SsaFunction} {masks : Unbox.Masks} {shadow : Specret.Values}
    {related : State World → State World → Prop} {s t : State World}
    (site : IntegerEdgeSite runtime source target sourceFunction targetFunction masks shadow related s t) :
    MatchStep (step runtime source) related s (step runtime target t) :=
  Unbox.match_edges site.sourceCode site.targetCode site.sourceChoice site.targetChoice site.sourceRead site.targetRead
    site.continuation

inductive IntegerSite (runtime : Runtime World) (source target : Program)
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    (edit : IntRewrite p q fi facts next count) (related : State World → State World → Prop)
    (s t : State World) : Prop where
  | rawConstant {dst : ssa.ValId} {n : I64}
      (placed : Unbox.InstructionAt q (RewrittenFunction edit) target t (.ConstSmall dst n)) :
      edit.grown.val_types.val[dst.val]? = some .I64 →
      related s (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot placed.entry dst)
        (.i64 (Int64.ofInt n.val)))) →
      IntegerSite runtime source target edit related s t
  | compute {op : U8} {l r dst lhs rhs : ssa.ValId} {a b : Int64}
      (checked : ArithmeticFacts facts fi op l r)
      (placed : Unbox.InstructionAt q (RewrittenFunction edit) target t (arithmeticRow op dst lhs rhs)) :
      edit.grown.val_types.val[dst.val]? = some .I64 →
      checked.leftRange.1.val ≤ a.toInt → a.toInt ≤ checked.leftRange.2.val →
      checked.rightRange.1.val ≤ b.toInt → b.toInt ≤ checked.rightRange.2.val →
      (CoreToFullSsa.operand placed.entry lhs).read t.frame.regs = some (.i64 a) →
      (CoreToFullSsa.operand placed.entry rhs).read t.frame.regs = some (.i64 b) →
      related s (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot placed.entry dst)
        (.i64 (Int64.ofInt ((SpecLoop.arithmeticOp op).eval a.toInt b.toInt))))) →
      IntegerSite runtime source target edit related s t
  | boxParam {dst raw : ssa.ValId} {n : Int64}
      (placed : Unbox.InstructionAt q (RewrittenFunction edit) target t (.BoxI64 dst raw)) :
      (CoreToFullSsa.operand placed.entry raw).read t.frame.regs = some (.i64 n) →
      related s (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot placed.entry dst) (.int n.toInt))) →
      IntegerSite runtime source target edit related s t
  | boxResult {op : U8} {l r dst raw : ssa.ValId} {a b : Int64}
      (checked : ArithmeticFacts facts fi op l r)
      (old : Unbox.InstructionAt p edit.analysis.original source s (arithmeticRow op dst l r))
      (placed : Unbox.InstructionAt q (RewrittenFunction edit) target t (.BoxI64 dst raw)) :
      edit.analysis.original.val_types.val[dst.val]? = some .Term →
      checked.leftRange.1.val ≤ a.toInt → a.toInt ≤ checked.leftRange.2.val →
      checked.rightRange.1.val ≤ b.toInt → b.toInt ≤ checked.rightRange.2.val →
      (CoreToFullSsa.operand old.entry l).read s.frame.regs = some (.int a.toInt) →
      (CoreToFullSsa.operand old.entry r).read s.frame.regs = some (.int b.toInt) →
      (CoreToFullSsa.operand placed.entry raw).read t.frame.regs =
        some (.i64 (Int64.ofInt ((SpecLoop.arithmeticOp op).eval a.toInt b.toInt))) →
      (let result := .int ((SpecLoop.arithmeticOp op).eval a.toInt b.toInt)
       related (s.advance.withRegs (s.frame.regs.write (CoreToFullSsa.slot old.entry dst) result))
         (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot placed.entry dst) result))) →
      IntegerSite runtime source target edit related s t
  | edge :
      IntegerEdgeSite runtime source target edit.analysis.original (RewrittenFunction edit)
        edit.masks edit.shadow related s t → IntegerSite runtime source target edit related s t
  | retained : MatchStep (step runtime source) related s (step runtime target t) →
      IntegerSite runtime source target edit related s t

theorem IntegerSite.matches {runtime : Runtime World} {source target : Program}
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    {edit : IntRewrite p q fi facts next count} {related : State World → State World → Prop} {s t : State World}
    (site : IntegerSite runtime source target edit related s t) :
    MatchStep (step runtime source) related s (step runtime target t) := by
  cases site with
  | rawConstant placed typed joined =>
    have code := placed.projection.trans (raw_const_projection placed.base placed.entry _ _ typed)
    exact (DualAbi.conversion_step code rfl rfl rfl).matches joined
  | @compute op _ _ dst lhs rhs _ _ checked placed typed lo hi lo' hi' left right joined =>
    have projection := raw_arithmetic_projection (f := RewrittenFunction edit) placed.base
      placed.entry (CoreToFullSsa.programLink q) (SpecLoop.arithmeticOp op) (dst := dst) (lhs := lhs) (rhs := rhs) typed
    rw [← arithmeticRow_eq] at projection
    have code := placed.projection.trans projection
    exact (SpecLoop.checked_step code left right (checked.bounds lo hi lo' hi')).matches joined
  | boxParam placed read joined =>
    exact (SpecLoop.box_step placed.projection read).matches joined
  | @boxResult op l r dst _ _ _ checked old placed typed lo hi lo' hi' left right value joined =>
    have projection := boxed_arithmetic_projection (f := edit.analysis.original) old.base old.entry
      (CoreToFullSsa.programLink p) (SpecLoop.arithmeticOp op) (dst := dst) (lhs := l) (rhs := r) typed
    rw [← arithmeticRow_eq] at projection
    have oldCode := old.projection.trans projection
    exact box_selected_result checked lo hi lo' hi' oldCode placed.projection left right value joined
  | edge site => exact site.matches
  | retained matched => exact matched

structure IntegerLink (runtime : Runtime World) (source target : Program) (s₀ t₀ : State World)
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    (edit : IntRewrite p q fi facts next count) where
  external : Exports
  sourceProjection : CoreToFullSsa.program p external = some source
  targetProjection : CoreToFullSsa.program q external = some target
  related : State World → State World → Prop
  initial : related s₀ t₀
  sites : ∀ s t, PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t →
    related s t → IntegerSite runtime source target edit related s t

theorem IntegerLink.refines {runtime : Runtime World} {source target : Program} {s₀ t₀ : State World}
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    {edit : IntRewrite p q fi facts next count} (link : IntegerLink runtime source target s₀ t₀ edit) :
    Refines runtime source target s₀ t₀ := by
  have matching (s t) (reached : PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t)
      (related : link.related s t) : MatchStep (step runtime source) link.related s (step runtime target t) :=
    (link.sites s t reached related).matches
  exact ⟨observable_trace_refines_paired runtime source target link.related s₀ t₀ link.initial matching,
    fun _ _ _ done => NativeTco.matched_final_run matching ⟨[], [], .refl _, .refl _, rfl⟩ link.initial done⟩

theorem integer_refinement (runtime : Runtime World) {p q : ssa.SsaProgram} {fi : Usize}
    {facts next : opt.facts.Facts} {count : U32}
    (run : opt.unbox.unbox_ints p fi facts = ok (count, q, next))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (link : ∀ edit : IntRewrite p q fi facts next count,
      Nonempty (IntegerLink runtime (program p) (program q) (initial p) (initial q) edit)) :
    Refines runtime (program p) (program q) (initial p) (initial q) := by
  rcases integer_production run with ⟨_, rfl, _⟩ | changed
  · exact ⟨fun _ visible => visible, fun fuel events _ done => ⟨fuel, events, done, rfl⟩⟩
  · obtain ⟨edit⟩ := changed
    obtain ⟨linked⟩ := link edit
    exact linked.refines

/-- These four searches concern instructions for which the reference
bridge has no specialized primitives. The conditions use the actual
searches, including the production float classification, and imply that
these stages do not alter the program, facts, or count. -/
structure SupportedScalar (p q : ssa.SsaProgram) (fi : Usize) (facts next : opt.facts.Facts) (count : U32)
    (stages : Sequence p q fi facts next count) : Prop where
  conversion : NoConversion stages.ints fi stages.intFacts
  squareRoot : NoSqrt stages.converted fi stages.conversionFacts
  truncation : NoTrunc stages.squareRoot fi stages.squareRootFacts
  comparison : NoComparison stages.truncated fi stages.truncFacts

/-- Semantic refinement of the actual scalar-unbox entry point. Integer
rewrites and float-phi rewrites use reachable-site links for their actual
results. The remaining float stages preserve supported executions under
their production search conditions. -/
theorem semantic_refinement (runtime : Runtime World) {p q : ssa.SsaProgram} {fi : Usize}
    {facts next : opt.facts.Facts} {count : U32}
    (run : opt.unbox.unbox p fi facts = ok (count, q, next))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (supported : ∀ stages : Sequence p q fi facts next count, SupportedScalar p q fi facts next count stages)
    (intLink : ∀ stages : Sequence p q fi facts next count,
      ∀ edit : IntRewrite p stages.ints fi facts stages.intFacts stages.nInt,
        Nonempty (IntegerLink runtime (program p) (program stages.ints) (initial p) (initial stages.ints) edit))
    (floatLink : ∀ stages : Sequence p q fi facts next count,
      ∀ edit : Unbox.Rewrite stages.compared q fi stages.comparisonFacts next stages.nFloat,
        Nonempty (Unbox.Linked runtime (program stages.compared) (program q) (initial stages.compared) (initial q) edit)) :
    Refines runtime (program p) (program q) (initial p) (initial q) := by
  obtain ⟨stages⟩ := production run
  have scope := supported stages
  have conversion := (float_conv_unchanged scope.conversion stages.conversionRun).2.1
  have squareRoot := (sqrt_unchanged scope.squareRoot stages.squareRootRun).2.1
  have truncation := (trunc_unchanged scope.truncation stages.truncRun).2.1
  have comparison := (float_cmp_unchanged scope.comparison stages.comparisonRun).2.1
  have middle := comparison.trans (truncation.trans (squareRoot.trans conversion))
  have integers := integer_refinement runtime stages.intRun program initial (intLink stages)
  have floats := Unbox.semantic_refinement runtime stages.floatRun program initial (floatLink stages)
  rw [middle] at floats
  exact integers.trans floats

/-- A successful projection of the integer-stage result supplies the
search conditions for square root, truncation, and comparison. The float
conversion search remains explicit because the bridge accepts its boxed
call form while lacking the emitted float conversion primitive. -/
theorem semantic_refinement_on_projection (runtime : Runtime World) {p q : ssa.SsaProgram}
    {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    (run : opt.unbox.unbox p fi facts = ok (count, q, next))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World) (external : Exports)
    (projection : ∀ stages : Sequence p q fi facts next count,
      CoreToFullSsa.program stages.ints external = some (program stages.ints))
    (conversion : ∀ stages : Sequence p q fi facts next count,
      NoConversion stages.ints fi stages.intFacts)
    (intLink : ∀ stages : Sequence p q fi facts next count,
      ∀ edit : IntRewrite p stages.ints fi facts stages.intFacts stages.nInt,
        Nonempty (IntegerLink runtime (program p) (program stages.ints) (initial p) (initial stages.ints) edit))
    (floatLink : ∀ stages : Sequence p q fi facts next count,
      ∀ edit : Unbox.Rewrite stages.compared q fi stages.comparisonFacts next stages.nFloat,
        Nonempty (Unbox.Linked runtime (program stages.compared) (program q) (initial stages.compared) (initial q) edit)) :
    Refines runtime (program p) (program q) (initial p) (initial q) := by
  apply semantic_refinement runtime run program initial ?_ intLink floatLink
  intro stages
  have conv := conversion stages
  have converted := (float_conv_unchanged conv stages.conversionRun).2.1
  have projectedConverted := projection stages
  rw [← converted] at projectedConverted
  have sqrt : NoSqrt stages.converted fi stages.conversionFacts := no_sqrt_of_projection projectedConverted
  have squareRoot := (sqrt_unchanged sqrt stages.squareRootRun).2.1
  have projectedSquareRoot := projectedConverted
  rw [← squareRoot] at projectedSquareRoot
  have trunc : NoTrunc stages.squareRoot fi stages.squareRootFacts := no_trunc_of_projection projectedSquareRoot
  have truncated := (trunc_unchanged trunc stages.truncRun).2.1
  have projectedTruncated := projectedSquareRoot
  rw [← truncated] at projectedTruncated
  exact ⟨conv, sqrt, trunc, no_comparison_of_projection projectedTruncated⟩

end BeamcProofs.Opt.Extracted.UnboxScalar
