import BeamcProofs.Opt.Extracted.ForwardParams
import BeamcProofs.Opt.Extracted.RewriteSubst
import BeamcProofs.Opt.Extracted.NativeTco
import BeamcProofs.Opt.Extracted.ValidatedSteps

namespace BeamcProofs.Opt.Extracted.ForwardRewrite

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok cast_usize)
open Spec FullMachine FullSsa FullPassSound ProgramSimulation InstDceFull

structure Forwarding (input output : ssa.SsaFunction) (count : U32) where
  edges : alloc.vec.Vec (alloc.vec.Vec (U32 × U32))
  preds : alloc.vec.Vec U32
  initial : alloc.vec.Vec ssa.ValId
  rows : alloc.vec.Vec ssa.SsaBlock
  table : alloc.vec.Vec ssa.ValId
  incoming : opt.rewrite.in_edges input = ok edges
  counts : opt.rewrite.pred_counts input = ok preds
  identity : opt.rewrite.identity_subst input.val_types.len = ok initial
  scan : opt.rewrite.forward_single_pred_params_loop0 input.blocks edges preds initial 0#u32 1#usize =
    ok (rows, table, count)
  finished : (0#u32 < count ∧ ∃ resolved,
    opt.rewrite.apply_subst { input with blocks := rows } table.slice = ok (output, resolved)) ∨
    (¬0#u32 < count ∧ output = { input with blocks := rows })

theorem Forwarding.layout {input output : ssa.SsaFunction} {count : U32}
    (forwarding : Forwarding input output count) :
    ForwardParams.layout forwarding.rows = ForwardParams.layout input.blocks :=
  ForwardParams.scan_preserves_layout forwarding.scan

theorem Forwarding.operand_rows {input output : ssa.SsaFunction} {count : U32}
    (forwarding : Forwarding input output count) (changed : 0#u32 < count) :
    ∃ resolved, opt.rewrite.resolve_subst forwarding.table.slice = ok resolved ∧
      ∀ (i : Nat) block, forwarding.rows.val[i]? = some block →
        ∃ rewritten, output.blocks.val[i]? = some rewritten ∧ RewriteSubst.Block resolved block rewritten := by
  rcases forwarding.finished with positive | untouched
  · obtain ⟨_, resolved, rewritten⟩ := positive
    have actual := RewriteSubst.apply_subst_rows rewritten
    exact ⟨resolved, actual.1, actual.2.2.2⟩
  · exact (untouched.1 changed).elim

/-- The production entry really executes three separate stages, the last one through the
validated wrapper (with the count it reports). -/
theorem production_runs {input output : ssa.SsaFunction} {count : U32}
    (run : ValidatedSteps.ForwardsTo input count output) :
    ∃ forwarded unrolled n u, ∃ (r : U32), ∃ intermediate, ∃ (st st1 : opt.OptStats),
      Nonempty (Forwarding input forwarded n) ∧
      opt.spec.unroll_counted forwarded = ok (u, unrolled) ∧
      opt.rewrite.remat_validated unrolled st = ok (r, output, st1) ∧
      n + u = ok intermediate ∧ intermediate + r = ok count := by
  obtain ⟨st, st', run⟩ := run
  simp only [opt.rewrite.forward_single_pred_params] at run
  obtain ⟨edges, incoming, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨preds, counted, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨initial, identity, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨rows, table, n⟩, scan, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨forwarded, forward, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨u, unrolled⟩, unroll, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨intermediate, added, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨r, rematerialized, st1⟩, remat, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨count', sum, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  refine ⟨forwarded, unrolled, n, u, r, intermediate, _, _, ⟨⟨edges, preds, initial, rows, table,
    incoming, counted, identity, scan, ?_⟩⟩, unroll, remat, added, sum⟩
  split at forward
  · rename_i changed
    simp only [alloc.vec.Vec.deref_mut, lift, bind_ok] at forward
    obtain ⟨⟨result, resolved⟩, applied, forward⟩ := (bind_eq_ok _ _ _).mp forward
    cases Result.ok_injective forward
    exact .inl ⟨changed, resolved, applied⟩
  · rename_i untouched
    exact .inr ⟨untouched, (Result.ok_injective forward).symm⟩

/-- The production entry really executes three separate stages.
The middle counted-loop transformation has its own input, output and count. -/
theorem production_stages {input output : ssa.SsaFunction} {count : U32}
    (run : ValidatedSteps.ForwardsTo input count output) :
    ∃ forwarded unrolled n u, ∃ (r : U32), ∃ intermediate,
      Nonempty (Forwarding input forwarded n) ∧
      opt.spec.unroll_counted forwarded = ok (u, unrolled) ∧
      ValidatedSteps.StepOutcome opt.rewrite.remat_consts unrolled output ∧
      n + u = ok intermediate ∧ intermediate + r = ok count := by
  obtain ⟨forwarded, unrolled, n, u, r, intermediate, _, _, forwarding, unroll, remat, added, sum⟩ :=
    production_runs run
  exact ⟨forwarded, unrolled, n, u, r, intermediate, forwarding, unroll,
    ValidatedSteps.remat_validated_outcome remat, added, sum⟩

/-- The projected source edge binds all parameters in parallel. At the
forwarded edge the target already has the same values under the names
recorded by the production table. Both machines execute their own
reduction charge at the same directed edge. -/
theorem forwarded_edge
    {blocks updated : alloc.vec.Vec ssa.SsaBlock} {b : Usize}
    {table assigned : alloc.vec.Vec ssa.ValId}
    (edit : ForwardParams.Edit blocks updated b table assigned) {args : alloc.vec.Vec ssa.ValId}
    (selected : edit.args = some args)
    (runtime : Runtime World) (s t : State World)
    (sourceEntry targetEntry : List ssa.ValId) (left right : Edge)
    {values : List (Nat × FullVal)}
    (_bindings : left.arguments = (edit.target.params.val.zip args.val).map (fun (param, arg) =>
      (CoreToFullSsa.slot sourceEntry param, CoreToFullSsa.operand sourceEntry arg)))
    (empty : right.arguments = []) (read : readArguments s.frame.regs left.arguments = some values)
    (related : List.Forall₂ (fun (param, arg) (slot, value) =>
      slot = CoreToFullSsa.slot sourceEntry param ∧
      (CoreToFullSsa.operand targetEntry arg).read t.frame.regs = some value)
      (edit.target.params.val.zip args.val) values)
    (bounded : ∀ pair ∈ edit.target.params.val.zip args.val, pair.1.val < table.val.length)
    (registers : RewriteSubst.Values table.deref sourceEntry targetEntry s.frame.regs t.frame.regs)
    (direction : left.target ≤ s.frame.point.pc ↔ right.target ≤ t.frame.point.pc) :
    let written := s.withRegs (writeArguments s.frame.regs values)
    let lhs := if left.target ≤ s.frame.point.pc then written.charge runtime 1 else ([], written)
    let rhs := if left.target ≤ s.frame.point.pc then t.charge runtime 1 else ([], t)
    execEdge runtime s left = .next lhs.1 (lhs.2.atPc left.target) ∧
    execEdge runtime t right = .next rhs.1 (rhs.2.atPc right.target) ∧
    RewriteSubst.Values assigned.deref sourceEntry targetEntry lhs.2.frame.regs rhs.2.frame.regs := by
  have assignment := edit.assignments
  rw [selected] at assignment
  change opt.rewrite.forward_single_pred_params_loop0_loop0 table edit.target.params args 0#usize = ok assigned at assignment
  have actual := RewriteSubst.forward_parameter_table assignment
  have result := RewriteSubst.bind_parameters_values sourceEntry targetEntry s.frame.regs t.frame.regs
    table.val _ values related bounded (by simpa [RewriteSubst.Values] using registers)
  have agreement : RewriteSubst.Values assigned.deref sourceEntry targetEntry
      (writeArguments s.frame.regs values) t.frame.regs := by
    simpa [RewriteSubst.Values, actual] using result
  have sourceJump : execEdge runtime s left =
      FullMachine.jump runtime (s.withRegs (writeArguments s.frame.regs values)) left.target := by
    unfold execEdge
    change (match readArguments s.frame.regs left.arguments with
      | none => TracedStep.stuck
      | some args => FullMachine.jump runtime (s.withRegs (writeArguments s.frame.regs args)) left.target) = _
    rw [read]
  have targetJump : execEdge runtime t right = FullMachine.jump runtime t right.target := by
    simp [execEdge, empty, State.withRegs]
  rw [sourceJump, targetJump]
  by_cases backward : left.target ≤ s.frame.point.pc
  · have other := direction.mp backward
    simpa only [State.withRegs, State.charge, FullMachine.jump, backward, other, ↓reduceIte, true_and] using agreement
  · have other : ¬right.target ≤ t.frame.point.pc := fun h => backward (direction.mpr h)
    simpa only [State.withRegs, FullMachine.jump, backward, other, ↓reduceIte, true_and] using agreement

/-- For an actual unconditional predecessor, the edited row carries no
arguments and still jumps to precisely the same destination. -/
theorem Edit.jump_rows {blocks updated : alloc.vec.Vec ssa.SsaBlock} {b : Usize}
    {table assigned : alloc.vec.Vec ssa.ValId}
    (edit : ForwardParams.Edit blocks updated b table assigned) {args : alloc.vec.Vec ssa.ValId}
    (selected : edit.args = some args) {dest : ssa.BlockId}
    (predecessorJump : edit.previous.term = .Jump dest args) :
    updated.val[edit.pred.val]? = some { edit.previous with
      term := .Jump dest (alloc.vec.Vec.new ssa.ValId) } ∧
    updated.val[b.val]? = some { edit.target with params := alloc.vec.Vec.new ssa.ValId } := by
  have opened := edit.opened
  rw [selected, predecessorJump] at opened
  simp only [opt.ir.arm_args_mut] at opened
  split at opened
  · have replace := congrArg Prod.snd (Result.ok_injective opened)
    let paramsCleared := { edit.target with params := alloc.vec.Vec.new ssa.ValId }
    have bInside := (List.getElem?_eq_some_iff.mp edit.targetAt).1
    have predInside : (UScalar.cast .Usize edit.pred).val <
        (blocks.set b paramsCleared).val.length := by
      rw [alloc.vec.Vec.set_val_eq, List.length_set, cast_usize]
      exact (List.getElem?_eq_some_iff.mp edit.previousAt).1
    have replacement := congrFun replace (some (alloc.vec.Vec.new ssa.ValId))
    change ssa.SsaTerm.Jump dest (alloc.vec.Vec.new ssa.ValId) =
      edit.replaceArgs (some (alloc.vec.Vec.new ssa.ValId)) at replacement
    have rows := edit.rows
    rw [selected, Option.map_some, ← replacement] at rows
    constructor
    · have lookup := congrArg (fun v : alloc.vec.Vec ssa.SsaBlock => v.val[edit.pred.val]?) rows
      change updated.val[edit.pred.val]? = _ at lookup
      rw [← cast_usize edit.pred, alloc.vec.Vec.set_val_eq, List.getElem?_set_self predInside] at lookup
      simpa only [cast_usize] using lookup
    · have lookup := congrArg (fun v : alloc.vec.Vec ssa.SsaBlock => v.val[b.val]?) rows
      change updated.val[b.val]? = _ at lookup
      rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by simpa only [cast_usize] using edit.distinct)] at lookup
      refine lookup.trans ?_
      rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self bInside]
  · have impossible := congrArg Prod.fst (Result.ok_injective opened)
    cases impossible

/-- Execution refinement from the optimized root to the original root,
including the final result of each terminating optimized run. -/
def Refines (runtime : Runtime World) (source target : Program) (s₀ t₀ : State World) : Prop :=
  ObservableTraceRefines (executionTraces runtime target t₀) (executionTraces runtime source s₀) ∧
  ∀ (fuel : Nat) (trace : Trace) (final : Final),
    TracedStep.run (step runtime target) fuel t₀ = (trace, some (.inl final)) →
    ∃ sourceFuel events, TracedStep.run (step runtime source) sourceFuel s₀ = (events, some (.inl final)) ∧
      eraseInternalEvents events = eraseInternalEvents trace

theorem Refines.trans {runtime : Runtime World} {a b c : Program} {s t u : State World}
    (first : Refines runtime a b s t) (second : Refines runtime b c t u) : Refines runtime a c s u := by
  refine ⟨fun _ visible => first.1 _ (second.1 _ visible), ?_⟩
  intro fuel trace final completed
  obtain ⟨middleFuel, middleEvents, middleRun, middleTrace⟩ := second.2 fuel trace final completed
  obtain ⟨sourceFuel, sourceEvents, sourceRun, sourceTrace⟩ := first.2 middleFuel middleEvents final middleRun
  exact ⟨sourceFuel, sourceEvents, sourceRun, sourceTrace.trans middleTrace⟩

/-- A single actual parameter edit is evaluated at an already-selected
FullSsa edge. The local relation exposes value aliases without requiring
an injective mapping from old parameter names to the surviving names. -/
structure EdgeSite (runtime : Runtime World) (source target : Program)
    (related : State World → State World → Prop) (s t : State World) where
  blocks : alloc.vec.Vec ssa.SsaBlock
  updated : alloc.vec.Vec ssa.SsaBlock
  block : Usize
  table : alloc.vec.Vec ssa.ValId
  assigned : alloc.vec.Vec ssa.ValId
  edit : ForwardParams.Edit blocks updated block table assigned
  args : alloc.vec.Vec ssa.ValId
  selected : edit.args = some args
  sourceEntry : List ssa.ValId
  targetEntry : List ssa.ValId
  left : Edge
  right : Edge
  sourceProjection : step runtime source s = execEdge runtime s left
  targetProjection : step runtime target t = execEdge runtime t right
  bindings : left.arguments = (edit.target.params.val.zip args.val).map (fun (param, arg) =>
    (CoreToFullSsa.slot sourceEntry param, CoreToFullSsa.operand sourceEntry arg))
  empty : right.arguments = []
  values : List (Nat × FullVal)
  read : readArguments s.frame.regs left.arguments = some values
  argumentValues : List.Forall₂ (fun (param, arg) (slot, value) =>
    slot = CoreToFullSsa.slot sourceEntry param ∧
    (CoreToFullSsa.operand targetEntry arg).read t.frame.regs = some value)
    (edit.target.params.val.zip args.val) values
  bounded : ∀ pair ∈ edit.target.params.val.zip args.val, pair.1.val < table.val.length
  registers : RewriteSubst.Values table.deref sourceEntry targetEntry s.frame.regs t.frame.regs
  direction : left.target ≤ s.frame.point.pc ↔ right.target ≤ t.frame.point.pc
  landed :
    let written := s.withRegs (writeArguments s.frame.regs values)
    let lhs := if left.target ≤ s.frame.point.pc then written.charge runtime 1 else ([], written)
    let rhs := if left.target ≤ s.frame.point.pc then t.charge runtime 1 else ([], t)
    RewriteSubst.Values assigned.deref sourceEntry targetEntry lhs.2.frame.regs rhs.2.frame.regs →
      related (lhs.2.atPc left.target) (rhs.2.atPc right.target)

theorem EdgeSite.match {runtime : Runtime World} {source target : Program}
    {related : State World → State World → Prop} {s t : State World}
    (site : EdgeSite runtime source target related s t) :
    MatchStep (step runtime source) related s (step runtime target t) := by
  obtain ⟨left, right, registers⟩ := forwarded_edge site.edit site.selected runtime s t
    site.sourceEntry site.targetEntry site.left site.right site.bindings site.empty site.read
    site.argumentValues site.bounded site.registers site.direction
  let written := s.withRegs (writeArguments s.frame.regs site.values)
  let lhs := if site.left.target ≤ s.frame.point.pc then written.charge runtime 1 else ([], written)
  let rhs := if site.left.target ≤ s.frame.point.pc then t.charge runtime 1 else ([], t)
  rw [site.targetProjection, right]
  refine ⟨lhs.1, lhs.2.atPc site.left.target, ?_, ?_, site.landed registers⟩
  · have stepped := site.sourceProjection.trans left
    simpa only [List.append_nil] using Steps.next stepped (.refl _)
  · change eraseInternalEvents lhs.1 = eraseInternalEvents rhs.1
    by_cases backwards : site.left.target ≤ s.frame.point.pc
    · simp only [lhs, rhs, backwards, ↓reduceIte, State.charge]
      have silent (reds : Nat) : eraseInternalEvents (charge runtime.sliceReds reds 1).1 = [] := by
        unfold charge
        split <;> simp [Spec.yieldTrace, eraseInternalEvents]
      simp only [silent]
    · simp only [lhs, rhs, backwards, ↓reduceIte]

inductive Site (runtime : Runtime World) (source target : Program)
    (related : State World → State World → Prop) (s t : State World) : Prop where
  | ordinary : MatchStep (step runtime source) related s (step runtime target t) → Site runtime source target related s t
  | forwarded : EdgeSite runtime source target related s t → Site runtime source target related s t

theorem Forwarding.semantic_refinement {input forwarded : ssa.SsaFunction} {count : U32}
    (forward : Forwarding input forwarded count) (runtime : Runtime World)
    (source target : Program) (related : State World → State World → Prop)
    (s₀ t₀ : State World) (start : related s₀ t₀)
    (cover : ∀ (_rows : ForwardParams.layout forward.rows = ForwardParams.layout input.blocks) s t,
      PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t →
      related s t → Site runtime source target related s t) : Refines runtime source target s₀ t₀ := by
  have matched (s t) (reached : PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t)
      (agreement : related s t) : MatchStep (step runtime source) related s (step runtime target t) := by
    cases cover forward.layout s t reached agreement with
    | ordinary matched => exact matched
    | forwarded site => exact site.match
  exact ⟨observable_trace_refines_paired runtime source target related s₀ t₀ start matched,
    fun _ _ _ finished => NativeTco.matched_final_run matched ⟨[], [], .refl _, .refl _, rfl⟩ start finished⟩

/-- Compose the three extracted phases in production order. The counted
unroller is isolated as the middle proof obligation. -/
theorem semantic_refinement (runtime : Runtime World) {input output : ssa.SsaFunction} {count : U32}
    (run : ValidatedSteps.ForwardsTo input count output)
    (source target : Program) (s₀ t₀ : State World)
    (cover : ∀ {forwarded unrolled n u},
      Forwarding input forwarded n →
      opt.spec.unroll_counted forwarded = ok (u, unrolled) →
      ValidatedSteps.StepOutcome opt.rewrite.remat_consts unrolled output →
      ∃ p q s t, Refines runtime source p s₀ s ∧ Refines runtime p q s t ∧ Refines runtime q target t t₀) :
    Refines runtime source target s₀ t₀ := by
  obtain ⟨_, _, _, _, _, _, ⟨forward⟩, unroll, remat, _, _⟩ := production_stages run
  obtain ⟨_, _, _, _, first, second, third⟩ := cover forward unroll remat
  exact first.trans (second.trans third)

end BeamcProofs.Opt.Extracted.ForwardRewrite
