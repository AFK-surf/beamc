import BeamcProofs.Opt.Extracted.MergeBlocksAlias
/-
  Parameters of a block with a single incoming arm alias the arm's arguments.

  `forward_single_pred_params` removes the parameters of a block `b` whose
  only incoming edge is one arm of block `a`'s terminator, a `Jump` or either
  side of a `Branch`, and substitutes the arm arguments for them. Along every
  reference run of the verified source function, each parameter and its
  argument hold the same value wherever `b`'s entry dominates the read. This
  generalizes the `Jump` case proved for `merge_blocks`.
-/

namespace BeamcProofs.Opt.Extracted.ForwardAlias

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (Link blockPc slot operand)
open BeamcProofs.Opt.Extracted.InstDceFull (readArguments writeArguments)
open MergeBlocksPreds
open MergeBlocksEntry

variable {World : Type}

/-- Block `b` is the destination of one arm of a terminator, which passes
`args` on that arm. -/
inductive ArmTo : ssa.SsaTerm → Nat → alloc.vec.Vec ssa.ValId → Prop
  | jump {target : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId} : ArmTo (.Jump target args) target.val args
  | yes {cond : ssa.ValId} {yes no : ssa.BlockId} {ys ns : alloc.vec.Vec ssa.ValId} :
      ArmTo (.Branch cond yes ys no ns) yes.val ys
  | no {cond : ssa.ValId} {yes no : ssa.BlockId} {ys ns : alloc.vec.Vec ssa.ValId} :
      ArmTo (.Branch cond yes ys no ns) no.val ns

theorem ArmTo.member {term : ssa.SsaTerm} {b : Nat} {args : alloc.vec.Vec ssa.ValId}
    (arm : ArmTo term b args) : b ∈ armTargets term := by
  cases arm with
  | jump => rw [armTargets_jump]; exact List.mem_singleton_self _
  | yes => rw [MergeBlocksPreds.armTargets_branch]; simp
  | no => rw [MergeBlocksPreds.armTargets_branch]; simp

/-- With one recorded incoming edge, the block named by an arm of `a` has no
other source edge. -/
theorem unique_arm_predecessor {f : ssa.SsaFunction} {preds : alloc.vec.Vec U32}
    (counted : opt.rewrite.pred_counts f = ok preds) {b : Nat} (hb : b < preds.val.length)
    (one : (preds.val[b]'hb).val = 1) {a : Nat} {blkA : ssa.SsaBlock}
    (atA : f.blocks.val[a]? = some blkA) (arm : b ∈ armTargets blkA.term) :
    ∀ x blk, f.blocks.val[x]? = some blk → b ∈ blockTargets blk →
      x = a ∧ blk = blkA ∧ blk.instrs.val.all (fun ins => (sideExit ins).map (·.val) ≠ some b) := by
  obtain ⟨others, noExit, _⟩ := single_incoming counted hb one atA arm
  intro x blk atX member
  by_cases same : x = a
  · subst same
    cases Option.some.inj (atX.symm.trans atA)
    refine ⟨rfl, rfl, ?_⟩
    simp only [List.all_eq_true, decide_eq_true_eq]
    intro ins hins hexit
    exact noExit (List.mem_filterMap.mpr ⟨ins, hins, hexit⟩)
  · exact absurd member (others x blk atX same)

/-- In the reference CFG, every edge into `b`'s entry leaves `a`'s terminator. -/
theorem arm_entry_source {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) {preds : alloc.vec.Vec U32}
    (counted : opt.rewrite.pred_counts f = ok preds) {b : Nat} (hb : b < preds.val.length)
    (one : (preds.val[b]'hb).val = 1) {a : Nat} {blkA : ssa.SsaBlock}
    (atA : f.blocks.val[a]? = some blkA) (arm : b ∈ armTargets blkA.term)
    {pc : Nat} {writes : List Nat}
    (inside : code.cfg.contains pc) (edge : code.cfg.edge pc (blockPc f base b) writes) :
    pc = blockPc f base a + blkA.instrs.val.length ∧
      ∃ term, (program.blocks f.mod_atom.val)[pc]? = some (.control term) ∧
        CoreToFullSsa.term f base code.entry.params.val code.resolve blkA.term code.link = some term := by
  have bInside : b < f.blocks.val.length := by
    have := (pred_counts_hits counted).1; omega
  obtain ⟨row, blk, atRow, source⟩ := cfg_entry_edge code inside edge bInside
  have member : b ∈ blockTargets blk := by
    rcases source with ⟨_, arm', _⟩ | ⟨i, ins, insAt, _, exit⟩
    · exact List.mem_append_right _ arm'
    · exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨ins, List.mem_of_getElem? insAt, exit⟩)
  obtain ⟨rfl, rfl, noExit⟩ := unique_arm_predecessor counted hb one atA arm row blk atRow member
  rcases source with ⟨pcAt, _, term, loaded, translated⟩ | ⟨i, ins, insAt, _, exit⟩
  · exact ⟨pcAt, term, pcAt ▸ loaded, translated⟩
  · exfalso
    simp only [List.all_eq_true, decide_eq_true_eq] at noExit
    exact noExit ins (List.mem_of_getElem? insAt) exit

/-- The lowered shape of an arm: a conditional whose edge to `b` binds the
parameters of `b` to the arm arguments. Any edge of it that lands at `b`'s
entry is that edge. -/
theorem arm_lowered {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {resolve : ssa.FuncId → Option Nat} {link : Link} {term : ssa.SsaTerm} {b : Nat}
    {args : alloc.vec.Vec ssa.ValId} {blkB : ssa.SsaBlock} {actual : Term}
    (arm : ArmTo term b args) (once : (armTargets term).count b = 1)
    (atB : f.blocks.val[b]? = some blkB)
    (lowered : CoreToFullSsa.term f base entry resolve term link = some actual) :
    ∃ cond yes no d, actual = .condBr cond yes no ∧ d ∈ [yes, no] ∧
      d.target = blockPc f base b ∧
      d.arguments = (blkB.params.val.zip args.val).map
        (fun (dst, arg) => (slot entry dst, operand entry arg)) ∧
      blkB.params.val.length = args.val.length ∧
      ∀ e ∈ [yes, no], e.target = blockPc f base b → e = d := by
  have bInside := (List.getElem?_eq_some_iff.mp atB).1
  have edgeShape : ∀ {dst : ssa.BlockId} {values : alloc.vec.Vec ssa.ValId} {e : Edge},
      CoreToFullSsa.edge f base entry dst values.val = some e →
      dst.val < f.blocks.val.length ∧ e.target = blockPc f base dst.val ∧
        (dst.val = b → e.arguments = (blkB.params.val.zip values.val).map
          (fun (dst, arg) => (slot entry dst, operand entry arg)) ∧
          blkB.params.val.length = values.val.length) := by
    intro dst values e built
    simp only [CoreToFullSsa.edge, Option.bind_eq_bind, Option.bind_eq_some_iff] at built
    obtain ⟨blk, found, built⟩ := built
    split at built
    · rename_i lengths
      simp only [Option.pure_def, Option.some.injEq] at built
      subst built
      refine ⟨(List.getElem?_eq_some_iff.mp found).1, rfl, fun named => ?_⟩
      rw [named] at found
      cases Option.some.inj (found.symm.trans atB)
      exact ⟨rfl, lengths⟩
    · cases built
  have injective : ∀ {x : Nat}, x < f.blocks.val.length → blockPc f base x = blockPc f base b → x = b := by
    intro x xInside same
    rcases Nat.lt_trichotomy x b with smaller | equal | larger
    · have := blockPc_gap f base smaller (Nat.le_of_lt bInside) xInside; omega
    · exact equal
    · have := blockPc_gap f base larger (Nat.le_of_lt xInside) bInside; omega
  cases arm with
  | @jump target _ =>
    simp only [CoreToFullSsa.term, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at lowered
    obtain ⟨d, built, rfl⟩ := lowered
    obtain ⟨_, landing, bound⟩ := edgeShape built
    obtain ⟨arguments, lengths⟩ := bound rfl
    refine ⟨_, d, d, d, rfl, by simp, landing, arguments, lengths, ?_⟩
    intro e member _
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at member
    exact member
  | @yes cond yes no ys ns =>
    simp only [CoreToFullSsa.term, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at lowered
    obtain ⟨dy, builtY, dn, builtN, rfl⟩ := lowered
    obtain ⟨_, landingY, boundY⟩ := edgeShape builtY
    obtain ⟨noInside, landingN, _⟩ := edgeShape builtN
    obtain ⟨arguments, lengths⟩ := boundY rfl
    refine ⟨_, dy, dn, dy, rfl, by simp, landingY, arguments, lengths, ?_⟩
    intro e member lands
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · rfl
    · exfalso
      have sameNo := injective noInside (landingN.symm.trans lands)
      rw [MergeBlocksPreds.armTargets_branch] at once
      simp [sameNo] at once
  | @no cond yes no ys ns =>
    simp only [CoreToFullSsa.term, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at lowered
    obtain ⟨dy, builtY, dn, builtN, rfl⟩ := lowered
    obtain ⟨yesInside, landingY, _⟩ := edgeShape builtY
    obtain ⟨_, landingN, boundN⟩ := edgeShape builtN
    obtain ⟨arguments, lengths⟩ := boundN rfl
    refine ⟨_, dy, dn, dn, rfl, by simp, landingN, arguments, lengths, ?_⟩
    intro e member lands
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exfalso
      have sameYes := injective yesInside (landingY.symm.trans lands)
      rw [MergeBlocksPreds.armTargets_branch] at once
      simp [sameYes] at once
    · rfl

/-- A lowered conditional that lands at the entry of `b` took the edge to
`b` and wrote its arguments. -/
theorem arm_step_regs {runtime : Runtime World} {program : Program} {s t : State World}
    {trace : Trace} {cond : Operand} {yes no d : Edge}
    (loaded : (program.blocks s.currentModule)[s.frame.point.pc]? =
      some (.control (.condBr cond yes no)))
    (stepped : FullSsa.step runtime program s = .next trace t)
    (unique : ∀ e ∈ [yes, no], e.target = t.frame.point.pc → e = d) :
    ∃ values, readArguments s.frame.regs d.arguments = some values ∧
      t.frame.regs = writeArguments s.frame.regs values := by
  unfold FullSsa.step at stepped
  rw [loaded] at stepped
  simp only [exec, execTerm] at stepped
  cases found : cond.read s.frame.regs with
  | none => rw [found] at stepped; cases stepped
  | some value =>
    rw [found] at stepped
    cases value <;> try cases stepped
    case bool choose =>
      simp only at stepped
      have chosen (e : Edge) (member : e ∈ [yes, no]) (taken : execEdge runtime s e = .next trace t) :
          ∃ values, readArguments s.frame.regs d.arguments = some values ∧
            t.frame.regs = writeArguments s.frame.regs values := by
        simp only [execEdge] at taken
        generalize reads : (List.mapM (m := Option) _ e.arguments : Option (List (Nat × FullVal))) = got
          at taken
        cases got with
        | none => cases taken
        | some values =>
          have landed : e.target = t.frame.point.pc ∧
              t.frame.regs = writeArguments s.frame.regs values := by
            simp only [FullMachine.jump] at taken
            split at taken <;> (injection taken with _ landed; subst landed; exact ⟨rfl, rfl⟩)
          have same := unique e member landed.1
          subst same
          refine ⟨values, ?_, landed.2⟩
          rw [← reads]; simp only [readArguments]
      cases choose
      · exact chosen no (by simp) stepped
      · exact chosen yes (by simp) stepped

/-- The lowered terminator of block `a` sits right after its instructions. -/
theorem terminator_code {program : Program} {f : ssa.SsaFunction} {base a : Nat}
    (code : ReferenceFunctionCode program f base) {blkA : ssa.SsaBlock}
    (atA : f.blocks.val[a]? = some blkA) :
    ∃ actual, (program.blocks f.mod_atom.val)[blockPc f base a + blkA.instrs.val.length]? =
        some (.control actual) ∧
      CoreToFullSsa.term f base code.entry.params.val code.resolve blkA.term code.link = some actual := by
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
  refine ⟨last, ?_, lastRun⟩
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

/-- **Arm-bound parameter alias.** Let block `b` have one recorded incoming
edge, an arm of block `a`'s terminator. In the verified source function,
parameter `p` of `b` is a GVN reference alias of the matching arm argument `x`. -/
theorem arm_value_alias {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base)
    (accepted : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    {preds : alloc.vec.Vec U32}
    (counted : opt.rewrite.pred_counts f = ok preds) {b : Nat} (hb : b < preds.val.length)
    (one : (preds.val[b]'hb).val = 1) (nonEntry : b ≠ 0) {a : Nat} {blkA blkB : ssa.SsaBlock}
    {args : alloc.vec.Vec ssa.ValId}
    (atA : f.blocks.val[a]? = some blkA) (arm : ArmTo blkA.term b args)
    (atB : f.blocks.val[b]? = some blkB) (distinct : a ≠ b)
    {k : Nat} {p x : ssa.ValId} (param : blkB.params.val[k]? = some p) (arg : args.val[k]? = some x)
    (runtime : Runtime World) :
    ReferenceValueAlias code runtime p x := by
  have bInside : b < f.blocks.val.length := by
    have := (pred_counts_hits counted).1; omega
  obtain ⟨_, _, once⟩ := single_incoming counted hb one atA arm.member
  obtain ⟨actual, loaded, lowered⟩ := terminator_code code atA
  obtain ⟨cond, yes, no, d, rfl, dMember, landing, arguments, lengths, uniqueEdge⟩ :=
    arm_lowered arm once atB lowered
  let entry := code.entry.params.val
  have unique := verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify accepted) fits
  have argMember : operand entry x ∈ controlOperands (.condBr cond yes no) := by
    have pair : (slot entry p, operand entry x) ∈ d.arguments := by
      rw [arguments]
      apply List.mem_map.mpr
      refine ⟨(p, x), ?_, rfl⟩
      exact List.mem_iff_getElem?.mpr ⟨k, by rw [List.getElem?_zip_eq_some]; exact ⟨param, arg⟩⟩
    simp only [controlOperands, List.mem_cons]
    refine .inr (List.mem_flatMap.mpr ⟨d, dMember, List.mem_map.mpr ⟨_, pair, rfl⟩⟩)
  obtain ⟨writer, xSite, xDom⟩ := code.terminator_reads_scope (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify accepted) fits edgesFit atA lowered argMember
  have pSite : ReferenceWriteSite f base p (blockPc f base b) :=
    ⟨b, 0, blkB, blkB.params.val, atB, rfl, List.mem_of_getElem? param, rfl⟩
  have entryAfterBase : blockPc f base b ≠ base := by
    have := CoreToFullSsa.blockPc_pos (f := f) (base := base) (Nat.pos_of_ne_zero nonEntry) (by omega)
    omega
  have viaArm : ∀ {excluded}, PathAvoids (CfgSuccessor code.cfg) excluded base (blockPc f base b) →
      ∃ previous, PathAvoids (CfgSuccessor code.cfg) excluded base previous ∧
        previous = (blockPc f base a + blkA.instrs.val.length) ∧ (previous = base ∨ previous ≠ excluded) := by
    intro excluded path
    obtain ⟨previous, prefixPath, ⟨writes, edge⟩, walk, endpoint⟩ := avoiding_last path entryAfterBase
    have inside := walk_inside code.closed walk
    exact ⟨previous, prefixPath, (arm_entry_source code counted hb one atA arm.member inside edge).1, endpoint⟩
  have repEarlier : DominatesFrom (CfgSuccessor code.cfg) base writer (blockPc f base b) := by
    by_cases root : writer = base
    · exact .inl root
    refine .inr fun path => ?_
    obtain ⟨previous, prefixPath, rfl, _⟩ := viaArm path
    rcases xDom with same | blocked
    · exact root same
    · exact blocked prefixPath
  have reachedTerm : ∀ {prior : State World} {process args callers},
      ReferenceRun code.cfg runtime program process args callers prior →
      prior.frame.point.pc = (blockPc f base a + blkA.instrs.val.length) → x ∉ blkB.params.val := by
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
    obtain ⟨previous, _, rfl, endpoint⟩ := viaArm avoid
    rcases endpoint with atBase | different
    · rcases xDom with same | blocked
      · exact entryAfterBase same
      · apply blocked
        rw [atBase]
        exact .refl
    · exact different rfl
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
    rw [arrives] at edge
    obtain ⟨atTerm, _⟩ := arm_entry_source code counted hb one atA arm.member inside edge
    have loadedHere : (program.blocks previous.currentModule)[previous.frame.point.pc]? =
        some (.control (.condBr cond yes no)) := by rw [local_, atTerm]; exact loaded
    obtain ⟨trace, _, stepped⟩ := transfer.localStepAt loadedHere rfl
    have fullStep := (scopedStep_next.mp stepped).1
    obtain ⟨written, read, regs⟩ := arm_step_regs loadedHere fullStep (fun e member lands =>
      uniqueEdge e member (lands.trans arrives))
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
  exact ReferenceValueAlias.of_write (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify accepted) fits pSite xSite entryAfterBase repEarlier agrees

/-- **Arm-bound parameter alias along runs.** Wherever `b`'s entry dominates
the PC of a reference run, parameter `p` and arm argument `x` agree. -/
theorem arm_param_alias {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base)
    (accepted : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    {preds : alloc.vec.Vec U32}
    (counted : opt.rewrite.pred_counts f = ok preds) {b : Nat} (hb : b < preds.val.length)
    (one : (preds.val[b]'hb).val = 1) (nonEntry : b ≠ 0) {a : Nat} {blkA blkB : ssa.SsaBlock}
    {args : alloc.vec.Vec ssa.ValId}
    (atA : f.blocks.val[a]? = some blkA) (arm : ArmTo blkA.term b args)
    (atB : f.blocks.val[b]? = some blkB) (distinct : a ≠ b)
    {k : Nat} {p x : ssa.ValId} (param : blkB.params.val[k]? = some p) (arg : args.val[k]? = some x)
    {runtime : Runtime World} {process : Process World} {values : List FullVal}
    {callers : List Continuation} {state : State World}
    (history : ReferenceRun code.cfg runtime program process values callers state)
    (readAfter : DominatesFrom (CfgSuccessor code.cfg) base (blockPc f base b) state.frame.point.pc) :
    state.frame.regs (slot code.entry.params.val p) = state.frame.regs (slot code.entry.params.val x) :=
  (arm_value_alias code accepted fits edgesFit counted hb one nonEntry atA arm atB distinct
    param arg runtime).sameValue history
    ⟨blockPc f base b, ⟨b, 0, blkB, blkB.params.val, atB, rfl, List.mem_of_getElem? param, rfl⟩, readAfter⟩

end BeamcProofs.Opt.Extracted.ForwardAlias
