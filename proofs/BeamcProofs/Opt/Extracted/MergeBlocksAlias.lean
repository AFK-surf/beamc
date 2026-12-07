import BeamcProofs.Opt.Extracted.MergeBlocksEntry
import BeamcProofs.Opt.Extracted.TcoStepCore
import BeamcProofs.Opt.FullPassSound.Gvn.ScopedExecution
/-
  Jump-bound parameters of a `merge_blocks` successor alias their arguments.

  `merge_blocks` splices successor `b` into its only predecessor `a` and later
  replaces each parameter `p` of `b` with the argument `x` of `a`'s `Jump`.
  Along every reference run of the verified source function, `p` and `x` hold
  the same value wherever `b`'s entry dominates the read.
-/

namespace BeamcProofs.Opt.Extracted.MergeBlocksEntry

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (Link blockPc slot operand)
open BeamcProofs.Opt.Extracted.InstDceFull (readArguments writeArguments)
open MergeBlocksPreds

variable {World : Type}

/-! ### 1. The jump step -/

/-- An unconditional lowered `Jump` writes its edge arguments. -/
theorem jump_step_regs {runtime : Runtime World} {program : Program} {s t : State World}
    {trace : Trace} {d : Edge}
    (loaded : (program.blocks s.currentModule)[s.frame.point.pc]? =
      some (.control (.condBr (.constant (.bool true)) d d)))
    (stepped : FullSsa.step runtime program s = .next trace t) :
    ∃ values, readArguments s.frame.regs d.arguments = some values ∧
      t.frame.regs = writeArguments s.frame.regs values := by
  unfold FullSsa.step at stepped
  rw [loaded] at stepped
  simp only [exec, execTerm, Operand.read, ↓reduceIte, execEdge] at stepped
  generalize reads : (List.mapM (m := Option) _ d.arguments : Option (List (Nat × FullVal))) = found at stepped
  have same : readArguments s.frame.regs d.arguments = found := by
    rw [← reads]; simp only [readArguments]; rfl
  cases found with
  | none => cases stepped
  | some values =>
    refine ⟨values, same, ?_⟩
    simp only [FullMachine.jump] at stepped
    split at stepped
    · cases stepped
      rfl
    · cases stepped
      rfl

private theorem write_outside (regs : RegFile) (pairs : List (Nat × FullVal)) {s : Nat}
    (outside : s ∉ pairs.map Prod.fst) : writeArguments regs pairs s = regs s := by
  induction pairs generalizing regs with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨dest, value⟩
    have different : dest ≠ s := fun same => outside (by simp [same])
    have notRest : s ∉ rest.map Prod.fst := fun member => outside (by simp [member])
    change writeArguments (regs.write dest value) rest s = regs s
    rw [ih _ notRest]
    simp [RegFile.write, different]

/-! ### 2. Edges into the spliced entry -/

/-- In the reference CFG, the only edge into `b`'s entry leaves `a`'s `Jump`. -/
theorem MergeBlocks.Output.entry_edge_source {program : Program} {f output : ssa.SsaFunction}
    {count : U32} {base : Nat} (code : ReferenceFunctionCode program f base)
    (plan : MergeBlocks.Output f output count) {b : Nat} (hb : b < plan.preds.val.length)
    (one : (plan.preds.val[b]'hb).val = 1) {a : Nat} {blkA : ssa.SsaBlock}
    {target : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId}
    (atA : f.blocks.val[a]? = some blkA) (jump : blkA.term = .Jump target args)
    (named : target.val = b) {pc : Nat} {writes : List Nat}
    (inside : code.cfg.contains pc) (edge : code.cfg.edge pc (blockPc f base b) writes) :
    pc = blockPc f base a + blkA.instrs.val.length := by
  have bInside : b < f.blocks.val.length := by
    have := (pred_counts_hits plan.predCounts).1; omega
  obtain ⟨row, blk, atRow, source⟩ := cfg_entry_edge code inside edge bInside
  have unique := MergeBlocksPreds.MergeBlocks.Output.unique_predecessor plan hb one atA jump named
  have member : b ∈ blockTargets blk := by
    rcases source with ⟨_, arm, _⟩ | ⟨i, ins, insAt, _, exit⟩
    · exact List.mem_append_right _ arm
    · exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨ins, List.mem_of_getElem? insAt, exit⟩)
  obtain ⟨rfl, rfl, noExit⟩ := unique row blk atRow member
  rcases source with ⟨pcAt, _⟩ | ⟨i, ins, insAt, _, exit⟩
  · exact pcAt
  · exfalso
    simp only [List.all_eq_true, decide_eq_true_eq] at noExit
    exact noExit ins (List.mem_of_getElem? insAt) exit

/-! ### 3. Arguments of the jump -/

private theorem read_names {regs : RegFile} :
    ∀ {pairs : List (Nat × Operand)} {values : List (Nat × FullVal)},
      readArguments regs pairs = some values → values.map Prod.fst = pairs.map Prod.fst
  | [], values, read => by
    simp only [readArguments, List.mapM_nil, Option.pure_def, Option.some.injEq] at read
    subst read; rfl
  | (dst, operand) :: pairs, values, read => by
    simp only [readArguments, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at read
    obtain ⟨first, firstRead, rest, restRead, rfl⟩ := read
    obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp firstRead
    simp only [List.map_cons, read_names restRead]

private theorem read_at {regs : RegFile} :
    ∀ {pairs : List (Nat × Operand)} {values : List (Nat × FullVal)} {k dst : Nat} {op : Operand},
      readArguments regs pairs = some values → pairs[k]? = some (dst, op) →
      ∃ v, op.read regs = some v ∧ values[k]? = some (dst, v)
  | [], _, _, _, _, _, atK => by simp at atK
  | (dst', operand) :: pairs, values, k, dst, op, read, atK => by
    simp only [readArguments, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at read
    obtain ⟨first, firstRead, rest, restRead, rfl⟩ := read
    obtain ⟨v, vRead, rfl⟩ := Option.map_eq_some_iff.mp firstRead
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at atK
      obtain ⟨rfl, rfl⟩ := atK
      exact ⟨v, vRead, rfl⟩
    | succ k =>
      simp only [List.getElem?_cons_succ] at atK ⊢
      exact read_at restRead atK

private theorem write_at (base : RegFile) :
    ∀ {values : List (Nat × FullVal)} {k dst : Nat} {v : FullVal},
      (values.map Prod.fst).Nodup → values[k]? = some (dst, v) →
      writeArguments base values dst = some v
  | [], _, _, _, _, atK => by simp at atK
  | (dst', v') :: values, k, dst, v, distinct, atK => by
    obtain ⟨notMem, distinctRest⟩ := List.nodup_cons.mp distinct
    change writeArguments (base.write dst' v') values dst = some v
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at atK
      obtain ⟨rfl, rfl⟩ := atK
      rw [write_outside _ _ notMem]
      simp [RegFile.write]
    | succ k =>
      simp only [List.getElem?_cons_succ] at atK
      exact write_at (base.write dst' v') distinctRest atK

/-- The lowered code at the end of block `a`, whose source terminator jumps
to `b`. -/
theorem jump_code {program : Program} {f : ssa.SsaFunction} {base a : Nat}
    (code : ReferenceFunctionCode program f base) {blkA blkB : ssa.SsaBlock}
    {target : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId}
    (atA : f.blocks.val[a]? = some blkA) (jump : blkA.term = .Jump target args)
    (atB : f.blocks.val[target.val]? = some blkB) :
    ∃ d : Edge, (program.blocks f.mod_atom.val)[blockPc f base a + blkA.instrs.val.length]? =
        some (.control (.condBr (.constant (.bool true)) d d)) ∧
      CoreToFullSsa.term f base code.entry.params.val code.resolve blkA.term code.link =
        some (.condBr (.constant (.bool true)) d d) ∧
      d.arguments = (blkB.params.val.zip args.val).map
        (fun (dst, arg) => (slot code.entry.params.val dst, operand code.entry.params.val arg)) ∧
      blkB.params.val.length = args.val.length := by
  have aInside := (List.getElem?_eq_some_iff.mp atA).1
  have layout : f.blocks.val = f.blocks.val.take a ++ blkA :: f.blocks.val.drop (a + 1) := by
    rw [← (List.getElem?_eq_some_iff.mp atA).2, ← List.drop_eq_getElem_cons aInside]
    exact (List.take_append_drop a _).symm
  obtain ⟨lowered, blockRun, size, placed⟩ := lowered_function_block code.entryRead layout code.lowered
  have prefixLength : (f.blocks.val.take a).length = a := by simp; omega
  rw [prefixLength] at placed
  simp only [CoreToFullSsa.block, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at blockRun
  obtain ⟨body, bodyRun, last, lastRun, rfl⟩ := blockRun
  have bodyLength : body.length = blkA.instrs.val.length := by
    simpa using size
  have termRun := lastRun
  rw [jump] at lastRun
  simp only [CoreToFullSsa.term, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at lastRun
  obtain ⟨d, edgeRun, rfl⟩ := lastRun
  simp only [CoreToFullSsa.edge, atB, Option.bind_eq_bind, Option.bind_some] at edgeRun
  split at edgeRun
  · rename_i lengths
    simp only [Option.pure_def, Option.some.injEq] at edgeRun
    subst edgeRun
    refine ⟨_, ?_, termRun, rfl, lengths⟩
    have atLast := placed blkA.instrs.val.length (by simp [bodyLength])
    have offsetInside : blockPc f base a - base + blkA.instrs.val.length < code.compiled.size := by
      by_contra outside
      rw [Array.getElem?_eq_none (by omega)] at atLast
      simp [bodyLength] at atLast
    have read := code.codeRead _ offsetInside
    have baseBelow : base ≤ blockPc f base a := by
      have := CoreToFullSsa.blockPc_mono_for_replacement f base 0 a (Nat.zero_le _) (by omega)
      simpa [blockPc] using this
    rw [show base + (blockPc f base a - base + blkA.instrs.val.length) =
      blockPc f base a + blkA.instrs.val.length by omega, atLast] at read
    simpa [bodyLength] using read
  · cases edgeRun

/-! ### 4. The alias -/

private theorem walk_of_run {cfg : FunctionCfg} {runtime : Runtime World} {program : Program}
    {process : Process World} {args : List FullVal} {callers : List Continuation} {state : State World}
    (run : FunctionRun cfg runtime program process args callers state) :
    Relation.ReflTransGen (CfgSuccessor cfg) cfg.entry state.frame.point.pc := by
  induction run with
  | entry => exact .refl
  | take _ _ edge ih => exact ih.tail ⟨_, edge⟩

private theorem walk_inside {cfg : FunctionCfg} {pc : Nat} (closed : cfg.Closed)
    (walk : Relation.ReflTransGen (CfgSuccessor cfg) cfg.entry pc) : cfg.contains pc := by
  induction walk with
  | refl => exact ⟨Nat.le_refl _, closed.entry⟩
  | tail _ step ih =>
    obtain ⟨_, edge⟩ := step
    exact closed.successor ih edge

/-- The last step of a path avoiding `excluded` ends at the target. -/
private theorem avoiding_last {edge : Nat → Nat → Prop} {excluded start finish : Nat}
    (path : PathAvoids edge excluded start finish) (moved : finish ≠ start) :
    ∃ previous, PathAvoids edge excluded start previous ∧ edge previous finish ∧
      Relation.ReflTransGen edge start previous ∧ (previous = start ∨ previous ≠ excluded) := by
  rcases Relation.ReflTransGen.cases_tail path with same | ⟨previous, prefixPath, step⟩
  · exact (moved (by first | exact same | exact same.symm)).elim
  · have walk : Relation.ReflTransGen edge start previous := by
      clear step
      induction prefixPath with
      | refl => exact .refl
      | tail _ taken ih => exact ih.tail taken.1
    refine ⟨previous, prefixPath, step.1, walk, ?_⟩
    rcases Relation.ReflTransGen.cases_tail prefixPath with same | ⟨_, _, earlier⟩
    · exact .inl same
    · exact .inr earlier.2

/-- **Jump-bound parameter alias.** Let an actual `opt.rewrite.merge_blocks`
run see a single incoming edge for block `b`, the source `Jump` of block `a`.
In the verified source function, parameter `p` of `b` is a GVN reference alias
of the matching jump argument `x`: wherever `p` is in scope, `x` is in scope
and both slots hold the same value along every reference run. -/
theorem merge_value_alias {program : Program} {f output : ssa.SsaFunction} {count : U32}
    {base : Nat} (code : ReferenceFunctionCode program f base)
    (accepted : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (run : opt.rewrite.merge_blocks f = ok (count, output)) {preds : alloc.vec.Vec U32}
    (counted : opt.rewrite.pred_counts f = ok preds) {b : Nat} (hb : b < preds.val.length)
    (one : (preds.val[b]'hb).val = 1) (nonEntry : b ≠ 0) {a : Nat} {blkA blkB : ssa.SsaBlock}
    {target : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId}
    (atA : f.blocks.val[a]? = some blkA) (jump : blkA.term = .Jump target args)
    (named : target.val = b) (atB : f.blocks.val[b]? = some blkB) (distinct : a ≠ b)
    {k : Nat} {p x : ssa.ValId} (param : blkB.params.val[k]? = some p) (arg : args.val[k]? = some x)
    (runtime : Runtime World) :
    ReferenceValueAlias code runtime p x := by
  obtain ⟨plan⟩ := MergeBlocks.production_output run
  have samePreds : plan.preds = preds := Result.ok_injective (plan.predCounts.symm.trans counted)
  subst samePreds
  have bInside : b < f.blocks.val.length := by
    have := (pred_counts_hits plan.predCounts).1; omega
  have atTarget : f.blocks.val[target.val]? = some blkB := named ▸ atB
  obtain ⟨d, loaded, lowered, arguments, lengths⟩ := jump_code code atA jump atTarget
  let entry := code.entry.params.val
  have unique := verified_unique_destinations accepted fits
  -- `x` is read by `a`'s terminator.
  have argMember : operand entry x ∈ controlOperands (.condBr (.constant (.bool true)) d d) := by
    have pair : (slot entry p, operand entry x) ∈ d.arguments := by
      rw [arguments]
      apply List.mem_map.mpr
      refine ⟨(p, x), ?_, rfl⟩
      exact List.mem_iff_getElem?.mpr ⟨k, by rw [List.getElem?_zip_eq_some]; exact ⟨param, arg⟩⟩
    simp only [controlOperands, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append, List.mem_map]
    exact .inr (.inl ⟨_, pair, rfl⟩)
  obtain ⟨writer, xSite, xDom⟩ := code.terminator_reads_scope accepted fits edgesFit atA lowered argMember
  -- The parameter's write site is `b`'s entry.
  have pSite : ReferenceWriteSite f base p (blockPc f base b) :=
    ⟨b, 0, blkB, blkB.params.val, atB, rfl, List.mem_of_getElem? param, rfl⟩
  have entryAfterBase : blockPc f base b ≠ base := by
    have := CoreToFullSsa.blockPc_pos (f := f) (base := base) (Nat.pos_of_ne_zero nonEntry) (by omega)
    omega
  -- Any path reaching `b`'s entry passes `a`'s terminator.
  have viaJump : ∀ {excluded}, PathAvoids (CfgSuccessor code.cfg) excluded base (blockPc f base b) →
      ∃ previous, PathAvoids (CfgSuccessor code.cfg) excluded base previous ∧ previous = (blockPc f base a + blkA.instrs.val.length) ∧
        (previous = base ∨ previous ≠ excluded) := by
    intro excluded path
    obtain ⟨previous, prefixPath, ⟨writes, edge⟩, walk, endpoint⟩ := avoiding_last path entryAfterBase
    have inside := walk_inside code.closed walk
    exact ⟨previous, prefixPath, MergeBlocks.Output.entry_edge_source code plan hb one atA jump named
      inside edge, endpoint⟩
  have repEarlier : DominatesFrom (CfgSuccessor code.cfg) base writer (blockPc f base b) := by
    by_cases root : writer = base
    · exact .inl root
    refine .inr fun path => ?_
    obtain ⟨previous, prefixPath, rfl, _⟩ := viaJump path
    rcases xDom with same | blocked
    · exact root same
    · exact blocked prefixPath
  -- `x` is not a parameter of `b`.
  have reachedTerm : ∀ {prior : State World} {process args callers},
      ReferenceRun code.cfg runtime program process args callers prior → prior.frame.point.pc = (blockPc f base a + blkA.instrs.val.length) →
      x ∉ blkB.params.val := by
    intro prior process actuals callers priorRun atTerm member
    have xAtB : ReferenceWriteSite f base x (blockPc f base b) :=
      ⟨b, 0, blkB, blkB.params.val, atB, rfl, member, rfl⟩
    have writerAtB := xSite.unique unique xAtB
    subst writerAtB
    have reach : Relation.ReflTransGen (CfgSuccessor code.cfg) base (blockPc f base a + blkA.instrs.val.length) := by
      rw [← atTerm]; exact walk_of_run priorRun.functionRun
    have sameNode : blockPc f base b ≠ (blockPc f base a + blkA.instrs.val.length) := by
      intro hit
      have aInside := (List.getElem?_eq_some_iff.mp atA).1
      rcases Nat.lt_trichotomy b a with smaller | same | larger
      · have gap := blockPc_gap f base smaller (Nat.le_of_lt aInside) bInside
        omega
      · exact distinct same.symm
      · have gap := blockPc_gap f base larger (Nat.le_of_lt bInside) aInside
        have : f.blocks.val[a] = blkA := Option.some.inj ((List.getElem?_eq_getElem aInside).symm.trans atA)
        rw [this] at gap
        omega
    have avoid := strict_dominator_prefix sameNode reach xDom
    obtain ⟨previous, _, rfl, endpoint⟩ := viaJump avoid
    rcases endpoint with atBase | different
    · rcases xDom with same | blocked
      · exact entryAfterBase same
      · apply blocked
        rw [atBase]
        exact .refl
    · exact different rfl
  -- Equality at the jump into `b`.
  have agrees : ∀ {process args callers current},
      ReferenceRun code.cfg runtime program process args callers current →
      current.frame.point.pc = blockPc f base b →
      current.frame.regs (slot entry p) = current.frame.regs (slot entry x) := by
    intro process actuals callers current currentRun arrives
    cases currentRun with
    | entry => exact (entryAfterBase arrives.symm).elim
    | @take previous _ writes priorRun transfer edge =>
    have functionRun := priorRun.functionRun
    have inside := functionRun.inFunction code.closed
    have local_ : previous.currentModule = f.mod_atom.val := functionRun.inModule
    obtain ⟨atTerm, trace, stepped⟩ := MergeBlocks.Output.entry_transfer code plan hb one atA jump named
      local_ inside edge arrives transfer
    have fullStep := (scopedStep_next.mp stepped).1
    obtain ⟨written, read, regs⟩ := jump_step_regs (by rw [local_, atTerm]; exact loaded) fullStep
    have notParam := reachedTerm priorRun atTerm
    rw [regs]
    have pairs : d.arguments = (blkB.params.val.map (slot entry)).zip (args.val.map (operand entry)) := by
      rw [arguments, List.zip_map]; rfl
    rw [pairs] at read
    have paramsDistinct : blkB.params.val.Nodup := by
      have blockNodup := (List.nodup_flatMap.mp unique).1 blkB (List.mem_of_getElem? atB)
      exact (List.nodup_append.mp blockNodup).1
    have slotsDistinct : (blkB.params.val.map (slot entry)).Nodup :=
      paramsDistinct.map (CoreToFullSsa.slot_injective entry)
    have names := read_names read
    have zipNames : ((blkB.params.val.map (slot entry)).zip (args.val.map (operand entry))).map Prod.fst =
        blkB.params.val.map (slot entry) := by
      rw [List.map_fst_zip]; simp [lengths]
    obtain ⟨v, vRead, vAt⟩ := read_at (k := k) (dst := slot entry p) (op := operand entry x) read (by
      rw [List.getElem?_zip_eq_some]; simp [param, arg])
    rw [write_at previous.frame.regs (by rw [names, zipNames]; exact slotsDistinct) vAt]
    have outside : slot entry x ∉ written.map Prod.fst := by
      rw [names, zipNames]
      intro member
      obtain ⟨y, yMember, ySlot⟩ := List.mem_map.mp member
      exact notParam (CoreToFullSsa.slot_injective entry ySlot ▸ yMember)
    rw [write_outside _ _ outside]
    exact vRead.symm
  exact ReferenceValueAlias.of_write accepted fits pSite xSite entryAfterBase repEarlier agrees

/-- **Jump-bound parameter alias.** Let an actual `opt.rewrite.merge_blocks`
run see a single incoming edge for block `b`, the source `Jump` of block `a`.
In the verified source function, parameter `p` of `b` and the matching jump
argument `x` hold the same value at every state of a reference run whose PC is
dominated by `b`'s entry. -/
theorem merge_param_alias {program : Program} {f output : ssa.SsaFunction} {count : U32}
    {base : Nat} (code : ReferenceFunctionCode program f base)
    (accepted : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (run : opt.rewrite.merge_blocks f = ok (count, output)) {preds : alloc.vec.Vec U32}
    (counted : opt.rewrite.pred_counts f = ok preds) {b : Nat} (hb : b < preds.val.length)
    (one : (preds.val[b]'hb).val = 1) (nonEntry : b ≠ 0) {a : Nat} {blkA blkB : ssa.SsaBlock}
    {target : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId}
    (atA : f.blocks.val[a]? = some blkA) (jump : blkA.term = .Jump target args)
    (named : target.val = b) (atB : f.blocks.val[b]? = some blkB) (distinct : a ≠ b)
    {k : Nat} {p x : ssa.ValId} (param : blkB.params.val[k]? = some p) (arg : args.val[k]? = some x)
    {runtime : Runtime World} {process : Process World} {values : List FullVal}
    {callers : List Continuation} {state : State World}
    (history : ReferenceRun code.cfg runtime program process values callers state)
    (readAfter : DominatesFrom (CfgSuccessor code.cfg) base (blockPc f base b) state.frame.point.pc) :
    state.frame.regs (slot code.entry.params.val p) = state.frame.regs (slot code.entry.params.val x) :=
  (merge_value_alias code accepted fits edgesFit run counted hb one nonEntry atA jump named atB distinct
    param arg runtime).sameValue history
    ⟨blockPc f base b, ⟨b, 0, blkB, blkB.params.val, atB, rfl, List.mem_of_getElem? param, rfl⟩, readAfter⟩

end BeamcProofs.Opt.Extracted.MergeBlocksEntry
