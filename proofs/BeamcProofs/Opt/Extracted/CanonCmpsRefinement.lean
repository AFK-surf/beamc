import BeamcProofs.Opt.Extracted.CanonCmpsProduction
import BeamcProofs.Opt.Extracted.CanonCmpsSimulation
import BeamcProofs.Opt.Extracted.UnboxScalarBridge

namespace BeamcProofs.Opt.Extracted.CanonCmps

open Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open ForwardRewrite ProgramSimulation
open Specret (Blocks Values)

variable {World : Type}

private theorem program_at_source {p : ssa.SsaProgram} {fi : Usize} {f : ssa.SsaFunction}
    (read : p.functions.val[fi.val]? = some f) : { p with functions := p.functions.set fi f } = p := by
  obtain ⟨inside, found⟩ := List.getElem?_eq_some_iff.mp read
  have same : p.functions.set fi f = p.functions := by
    apply alloc.vec.Vec.ext
    rw [alloc.vec.Vec.set_val_eq, ← found, List.set_getElem_self inside]
  rw [same]

theorem History.no_comparisons {fi : Usize} {uses : alloc.vec.Vec U32} {before after : Blocks}
    {facts next : opt.facts.Facts} {n : Nat} {count : U32}
    (history : History fi uses before facts n after next count) (clean : NoBoxedCmp before) :
    after = before ∧ next = facts ∧ count = 0#u32 := by
  induction history with
  | start => exact ⟨rfl, rfl, rfl⟩
  | append _ step prior =>
    obtain ⟨rfl, rfl, rfl⟩ := prior
    cases step with
    | keep => exact ⟨rfl, rfl, rfl⟩
    | change changed =>
      have impossible := (changed.comparisons.no_comparisons clean).2
      cases impossible

/-- Successful use of the unextended whole-program bridge rules out all
boxed comparisons. On that fragment production makes no changes. -/
theorem unchanged_on_projection {fi : Usize} {p q : ssa.SsaProgram}
    {facts next : opt.facts.Facts} {count : U32} {external : Exports} {source : Program}
    (run : opt.fold.canon_cmps p fi facts = ok (count, q, next))
    (projected : CoreToFullSsa.program (funIndex := none) p external = some source) :
    q = p ∧ next = facts ∧ count = 0#u32 := by
  obtain ⟨edit⟩ := production run
  have clean : NoBoxedCmp edit.source.blocks := by
    intro row rowAt dsts op args exit present
    obtain ⟨_, _, _, impossible⟩ := UnboxScalar.projected_instruction projected
      (List.mem_of_getElem? edit.sourceAt) rowAt present
    simp [CoreToFullSsa.instr, CoreToFullSsa.prim] at impossible
  obtain ⟨rows, facts, count⟩ := edit.history.no_comparisons clean
  have output := edit.install
  rw [rows] at output
  exact ⟨output.trans (program_at_source edit.sourceAt), facts, count⟩

theorem semantic_refinement_on_projection (runtime : Runtime World) {fi : Usize}
    {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {count : U32}
    {external : Exports} {source target : Program} (initial : State World)
    (run : opt.fold.canon_cmps p fi facts = ok (count, q, next))
    (sourceCode : CoreToFullSsa.program (funIndex := none) p external = some source)
    (targetCode : CoreToFullSsa.program (funIndex := none) q external = some target) :
    Refines runtime source target initial initial := by
  have same := (unchanged_on_projection run sourceCode).1
  rw [same, sourceCode] at targetCode
  cases Option.some.inj targetCode
  exact ⟨fun _ trace => trace, fun fuel events _ done => ⟨fuel, events, done, rfl⟩⟩

private theorem guard_projection (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (names : List String) (cond lhs rhs : ssa.ValId) (kind : ssa.CmpOp)
    (yes no : ssa.BlockId) (ys ns dsts args : Values) (failure : Edge)
    (one : dsts.val = [cond]) (binary : args.val = [lhs, rhs])
    (noArgs : ns.val = []) (edge : CoreToFullSsa.edge f base entry no [] = some failure) :
    LiftCompare.comparisonGuard f base entry names (.Prim dsts (.Cmp kind) args none)
      (.Branch cond yes ys no ns) =
        some ⟨LiftCompare.comparisonPrim names kind,
          [CoreToFullSsa.operand entry lhs, CoreToFullSsa.operand entry rhs], [], some failure.target⟩ := by
  simp [LiftCompare.comparisonGuard, one, binary, noArgs, edge]

/-- An actual changed comparison is projected with its paired branch.
The existing FullSsa guard projection needs argument-free failure edges;
the fail edge is swapped together with the comparison. -/
structure GuardSite (runtime : Runtime World) (source target : Program)
    {fi b : Usize} {uses : alloc.vec.Vec U32} {before after : Blocks}
    {facts next : opt.facts.Facts} {n m : U32} (edit : BranchEdit fi b uses before after facts next n m)
    (related : State World → State World → Prop) (s t : State World) where
  function : ssa.SsaFunction
  sourceBlocks : function.blocks = before
  names : List String
  old : ssa.CmpOp
  new : ssa.CmpOp
  complementary : Complement old new
  index : Nat
  dsts : Values
  args : Values
  one : dsts.val = [edit.cond]
  lhs : ssa.ValId
  rhs : ssa.ValId
  binary : args.val = [lhs, rhs]
  sourceRow : edit.original.instrs.val[index]? = some (.Prim dsts (.Cmp old) args none)
  targetRow : edit.selected.instrs.val[index]? = some (.Prim dsts (.Cmp new) args none)
  sourceBase : Nat
  targetBase : Nat
  sourceEntry : List ssa.ValId
  targetEntry : List ssa.ValId
  sourceFail : Edge
  targetFail : Edge
  sourceEdge : CoreToFullSsa.edge function sourceBase sourceEntry edit.no [] = some sourceFail
  targetEdge : CoreToFullSsa.edge { function with blocks := after } targetBase targetEntry edit.yes [] = some targetFail
  originalFailEmpty : edit.noArgs.val = []
  swappedFailEmpty : edit.yesArgs.val = []
  sourceCode : CoreToFullSsa.codeAt source s =
    (LiftCompare.comparisonGuard function sourceBase sourceEntry names (.Prim dsts (.Cmp old) args none)
      edit.original.term).map Block.prim
  targetCode : CoreToFullSsa.codeAt target t =
    (LiftCompare.comparisonGuard { function with blocks := after } targetBase targetEntry names
      (.Prim dsts (.Cmp new) args none)
      (.Branch edit.cond edit.no edit.noArgs edit.yes edit.yesArgs)).map Block.prim
  forwardSource : s.frame.point.pc < sourceFail.target
  forwardTarget : t.frame.point.pc < targetFail.target
  left : FullVal
  right : FullVal
  sourceLeft : (CoreToFullSsa.operand sourceEntry lhs).read s.frame.regs = some left
  sourceRight : (CoreToFullSsa.operand sourceEntry rhs).read s.frame.regs = some right
  targetLeft : (CoreToFullSsa.operand targetEntry lhs).read t.frame.regs = some left
  targetRight : (CoreToFullSsa.operand targetEntry rhs).read t.frame.regs = some right
  passes : Bool
  decision : LiftCompare.comparisonResult names left right old = some passes
  landing : related (guardState s passes sourceFail.target) (guardState t (!passes) targetFail.target)

theorem GuardSite.matchStep {runtime : Runtime World} {source target : Program}
    {fi b : Usize} {uses : alloc.vec.Vec U32} {before after : Blocks} {facts next : opt.facts.Facts}
    {n m : U32} {edit : BranchEdit fi b uses before after facts next n m}
    {related : State World → State World → Prop} {s t : State World}
    (site : GuardSite runtime source target edit related s t) :
    MatchStep (step runtime source) related s (step runtime target t) := by
  have sourceCode := site.sourceCode
  rw [edit.branch, guard_projection site.function site.sourceBase site.sourceEntry site.names edit.cond
    site.lhs site.rhs site.old edit.yes edit.no edit.yesArgs edit.noArgs site.dsts site.args
    site.sourceFail site.one site.binary site.originalFailEmpty site.sourceEdge] at sourceCode
  have targetCode := site.targetCode
  rw [guard_projection { site.function with blocks := after } site.targetBase site.targetEntry site.names
    edit.cond site.lhs site.rhs site.new edit.no edit.yes edit.noArgs edit.yesArgs site.dsts site.args
    site.targetFail site.one site.binary site.swappedFailEmpty site.targetEdge] at targetCode
  have first := guard_step runtime source s site.names site.old _ _ _ _ _ site.passes
    sourceCode site.sourceLeft site.sourceRight site.forwardSource site.decision
  have second := guard_step runtime target t site.names site.new _ _ _ _ _ (!site.passes)
    targetCode site.targetLeft site.targetRight site.forwardTarget
    (site.complementary.result site.names _ _ _ site.decision)
  rw [second]
  exact ⟨[], _, .next first (.refl _), rfl, site.landing⟩

/-- Local bridge obligations for one production block change. Ordinary
sites supply the correspondence of retained instructions and relocated PCs. -/
structure Linked (runtime : Runtime World) (source target : Program) (s₀ t₀ : State World)
    {fi b : Usize} {uses : alloc.vec.Vec U32} {before after : Blocks} {facts next : opt.facts.Facts}
    {n m : U32} (edit : BranchEdit fi b uses before after facts next n m) where
  related : State World → State World → Prop
  initial : related s₀ t₀
  sites : ∀ s t, PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t → related s t →
    Nonempty (GuardSite runtime source target edit related s t) ∨
      MatchStep (step runtime source) related s (step runtime target t)

theorem Linked.refines {runtime : Runtime World} {source target : Program} {s₀ t₀ : State World}
    {fi b : Usize} {uses : alloc.vec.Vec U32} {before after : Blocks} {facts next : opt.facts.Facts}
    {n m : U32} {edit : BranchEdit fi b uses before after facts next n m}
    (link : Linked runtime source target s₀ t₀ edit) : Refines runtime source target s₀ t₀ := by
  have matching (s t) (reached : PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t)
      (related : link.related s t) : MatchStep (step runtime source) link.related s (step runtime target t) := by
    rcases link.sites s t reached related with present | same
    · obtain ⟨site⟩ := present
      exact site.matchStep
    · exact same
  exact ⟨observable_trace_refines_paired runtime source target link.related s₀ t₀ link.initial matching,
    fun _ _ _ done => NativeTco.matched_final_run matching ⟨[], [], .refl _, .refl _, rfl⟩ link.initial done⟩

/-- Assemble the reference execution of the actual production pass from
its block edits. The evidence at a changed guard uses the existing paired
comparison projection, while the plain program bridge is handled above. -/
theorem semantic_refinement (runtime : Runtime World) {fi : Usize}
    {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {count : U32}
    (run : opt.fold.canon_cmps p fi facts = ok (count, q, next))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (links : ∀ output : Rewrite fi p q facts next count,
      ∀ {b before after known updated n m}
        (edit : BranchEdit fi b output.uses before after known updated n m),
        let prior := { p with functions := p.functions.set fi { output.source with blocks := before } }
        let result := { p with functions := p.functions.set fi { output.source with blocks := after } }
        Nonempty (Linked runtime (program prior) (program result) (initial prior) (initial result) edit)) :
    Refines runtime (program p) (program q) (initial p) (initial q) := by
  obtain ⟨output⟩ := production run
  let assembled (rows : Blocks) := { p with functions := p.functions.set fi { output.source with blocks := rows } }
  have first : assembled output.source.blocks = p := program_at_source output.sourceAt
  have proof {i rows known n} (history : History fi output.uses output.source.blocks facts i rows known n) :
      Refines runtime (program p) (program (assembled rows)) (initial p) (initial (assembled rows)) := by
    induction history with
    | start =>
      rw [first]
      exact ⟨fun _ trace => trace, fun fuel events _ done => ⟨fuel, events, done, rfl⟩⟩
    | append _ step previous =>
      cases step with
      | keep => exact previous
      | change changed =>
        obtain ⟨link⟩ := links output changed
        exact previous.trans link.refines
  rw [output.install]
  exact proof output.history

end BeamcProofs.Opt.Extracted.CanonCmps
