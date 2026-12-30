import BeamcProofs.Opt.Preserve.Facts
import BeamcProofs.Opt.FullPassSound.Gvn.ReferenceLink

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Spec FullMachine FullSsa

local elab "unfoldPrimitive " helper:ident " at " hyp:ident : tactic => do
  let namespaceName := `BeamcProofs.Spec
  let declaration := Lean.mkPrivateNameCore `BeamcProofs.Spec.FullPrim
    (namespaceName.append helper.getId)
  Lean.Elab.Tactic.unfoldLocalDecl declaration (← Lean.Elab.Tactic.getFVarId hyp)

/-- Successful evaluation of an expression keyed by GVN neither emits an
event nor modifies the process. -/
theorem numbered_success_is_quiet (op : Prim) (numbered : op.valueNumberable = true)
    (runtime : Runtime World) (modAtom : Nat) (initial output : Process World)
    (args results : List FullVal) (trace : Trace)
    (evaluated : op.eval runtime modAtom initial args = .values results output trace) :
    output = initial ∧ trace = [] := by
  cases op <;> simp only [Prim.valueNumberable, Bool.false_eq_true] at numbered
  all_goals simp only [Prim.eval] at evaluated
  all_goals unfoldPrimitive evalIndependent at evaluated
  all_goals unfoldPrimitive arithmetic at evaluated
  all_goals try unfold arithOutcome at evaluated
  all_goals unfoldPrimitive divRem at evaluated
  all_goals unfoldPrimitive fixnumCheckedOutcome at evaluated
  all_goals repeat' first
    | contradiction
    | cases evaluated; exact ⟨rfl, rfl⟩
    | dsimp only at evaluated
    | split at evaluated

open Aeneas Aeneas.Std

/-- A concrete reference definition produces an available expression at its
sequential successor when its result slot is distinct from its operand slots. -/
theorem ReferenceFunctionCode.available_after_local_definition
    {program : Program} {f : BeamcCore.Opt.ssa.SsaFunction} {base row index slot : Nat}
    {block : BeamcCore.Opt.ssa.SsaBlock} {instruction : BeamcCore.Opt.ssa.SsaInstr} {body : PrimBlock}
    {runtime : Runtime World} {before after : State World} {trace : Trace}
    (code : ReferenceFunctionCode program f base)
    (blockAt : f.blocks.val[row]? = some block)
    (point : block.instrs.val[index]? = some instruction)
    (lowered : Extracted.CoreToFullSsa.instr f base code.entry.params.val instruction code.link =
      some (.prim body))
    (located : before.frame.point.pc = Extracted.CoreToFullSsa.blockPc f base row + index)
    (moduleAt : before.currentModule = f.mod_atom.val)
    (next : after.frame.point.pc = before.frame.point.pc + 1)
    (outputs : body.replacements = [slot])
    (handlers : before.frame.handlers = [])
    (numbered : body.op.valueNumberable = true)
    (fresh : slot ∉ body.args.flatMap operandSlots)
    (takes : ssaLocalStep runtime program before = .next trace after) :
    Available runtime after.currentModule after.frame.regs slot body.op body.args ∧ trace = [] := by
  obtain ⟨actual, _, stack, _⟩ := scopedStep_next.mp takes
  obtain ⟨codeBlock, placed, translated⟩ := code.instruction_at blockAt point
  have reads : (program.blocks before.currentModule)[before.frame.point.pc]? = some (.prim body) := by
    rw [moduleAt, located, placed, Option.some.inj (translated.symm.trans lowered)]
  have executes : execPrim runtime before body = .next trace after := by
    simpa only [FullSsa.step, reads, FullSsa.exec] using actual
  obtain ⟨inputs, value, resultProcess, operands, evaluates, committed⟩ :=
    code.sequential_primitive_evaluates blockAt point lowered located next outputs
      handlers stack.symm executes
  obtain ⟨pureResult, silent⟩ := numbered_success_is_quiet body.op numbered runtime
    before.currentModule before.process resultProcess inputs [value] trace evaluates
  subst resultProcess trace
  rw [committed]
  exact ⟨available_of_success runtime before body.op body.args slot operands evaluates fresh, rfl⟩

/-- Paths may start at the excluded point. Every recorded successor must
differ from that point. -/
def PathAvoids {Node : Type} (edge : Node → Node → Prop) (excluded start finish : Node) : Prop :=
  Relation.ReflTransGen (fun src dst => edge src dst ∧ dst ≠ excluded) start finish

/-- Relative dominance includes the entry point. -/
def DominatesFrom {Node : Type} (edge : Node → Node → Prop) (start definition use : Node) : Prop :=
  definition = start ∨ ¬ PathAvoids edge definition start use

private theorem map_execution_path {Node : Type} {left right : Node → Node → Prop}
    (mapStep : ∀ {a b}, left a b → right a b)
    {start finish : Node} (path : Relation.ReflTransGen left start finish) :
    Relation.ReflTransGen right start finish := by
  induction path with
  | refl => exact .refl
  | tail previous edge lifted => exact lifted.tail (mapStep edge)

private theorem first_arrival_or_avoidance {Node : Type} {edge : Node → Node → Prop}
    {start finish excluded : Node} (path : Relation.ReflTransGen edge start finish) :
    PathAvoids edge excluded start finish ∨
      ∃ previous, PathAvoids edge excluded start previous ∧ edge previous excluded := by
  classical
  induction path with
  | refl => exact .inl .refl
  | @tail previous current prefixPath step ih =>
    rcases ih with avoids | already
    · by_cases same : current = excluded
      · exact .inr ⟨previous, avoids, same ▸ step⟩
      · exact .inl (avoids.tail ⟨step, same⟩)
    · exact .inr already

private theorem avoids_endpoint {Node : Type} {edge : Node → Node → Prop}
    {start finish excluded : Node} (initial : start ≠ excluded)
    (path : PathAvoids edge excluded start finish) : finish ≠ excluded := by
  induction path with
  | refl => exact initial
  | tail _ edge _ => exact edge.2

/-- A strict dominator of a reachable definition has an entry path which
avoids that definition. Take the prefix before its first occurrence. -/
theorem strict_dominator_prefix {Node : Type} {edge : Node → Node → Prop}
    {start operand definition : Node} (different : operand ≠ definition)
    (reachable : Relation.ReflTransGen edge start definition)
    (dominates : DominatesFrom edge start operand definition) :
    PathAvoids edge definition start operand := by
  classical
  rcases dominates with root | noBypass
  · rw [root]
    exact .refl
  by_cases atRoot : start = definition
  · exact (noBypass (atRoot ▸ (Relation.ReflTransGen.refl : PathAvoids edge operand start start))).elim
  rcases first_arrival_or_avoidance (excluded := definition) reachable with bypass | ⟨before, early, arrived⟩
  · exact (avoids_endpoint atRoot bypass rfl).elim
  · rcases first_arrival_or_avoidance (excluded := operand) early with avoidsBoth | ⟨older, preceding, takes⟩
    · have ignoresOperand : PathAvoids edge operand start before :=
        map_execution_path (fun transition => ⟨transition.1.1, transition.2⟩) avoidsBoth
      exact (noBypass (ignoresOperand.tail ⟨arrived, different.symm⟩)).elim
    · have avoidsDefinition : PathAvoids edge definition start older :=
        map_execution_path (fun transition => transition.1) preceding
      exact avoidsDefinition.tail takes

/-- After the last representative definition, a strictly earlier dominating
operand definition cannot occur on the path to a dominated use. -/
theorem operand_definition_requires_representative {Node : Type} {edge : Node → Node → Prop}
    {start operand definition use : Node} (different : operand ≠ definition)
    (reachable : Relation.ReflTransGen edge start definition)
    (operandDominates : DominatesFrom edge start operand definition)
    (definitionDominates : DominatesFrom edge start definition use)
    (afterOperand : PathAvoids edge definition operand use) : False := by
  have prefixPath := strict_dominator_prefix different reachable operandDominates
  rcases definitionDominates with root | rulesOut
  · rcases operandDominates with operandRoot | rulesOut
    · exact different (operandRoot.trans root.symm)
    · exact rulesOut (root.symm ▸ (Relation.ReflTransGen.refl : PathAvoids edge operand start start))
  · exact rulesOut (prefixPath.trans afterOperand)

/-- An activation suffix after a chosen continuation omits later visits to
that program point. -/
private def AvoidingSuffix (cfg : FunctionCfg) (runtime : Runtime World) (program : Program)
    (excluded : Nat) (earlier later : State World) : Prop :=
  Relation.ReflTransGen (fun source target =>
    (∃ writes, FunctionTransfer runtime program source target writes ∧
      cfg.edge source.frame.point.pc target.frame.point.pc writes) ∧
    target.frame.point.pc ≠ excluded) earlier later

/-- A transfer within a reference activation keeps the actual local step
when the source PC contains a primitive. A resumed call supplies a control
instruction lookup, which excludes such a local definition step. -/
structure ReferenceTransfer (runtime : Runtime World) (program : Program)
    (before after : State World) (writes : List Nat) : Prop where
  registers : FunctionTransfer runtime program before after writes
  localStepAt : ∀ {block}, (program.blocks before.currentModule)[before.frame.point.pc]? = some block →
    ssaLocalBlock block = true →
    ∃ trace, before.frame.handlers = [] ∧ ssaLocalStep runtime program before = .next trace after

theorem ReferenceTransfer.primitive {runtime : Runtime World} {program : Program}
    {before after : State World} {writes : List Nat} {body : PrimBlock}
    (transfer : ReferenceTransfer runtime program before after writes)
    (loaded : (program.blocks before.currentModule)[before.frame.point.pc]? = some (.prim body)) :
    ∃ trace, before.frame.handlers = [] ∧ ssaLocalStep runtime program before = .next trace after :=
  transfer.localStepAt loaded rfl

theorem ReferenceTransfer.localStep {runtime : Runtime World} {program : Program}
    {before after : State World} {trace : Trace} {writes : List Nat}
    (takes : ssaLocalStep runtime program before = .next trace after)
    (effect : RegisterEffect before.frame.regs after.frame.regs writes)
    (noHandlers : before.frame.handlers = []) :
    ReferenceTransfer runtime program before after writes :=
  ⟨.step takes effect, fun _ _ => ⟨trace, noHandlers, takes⟩⟩

theorem ReferenceTransfer.controlStep {runtime : Runtime World} {program : Program}
    {before after : State World} {writes : List Nat} {term : Term}
    (lookup : (program.blocks before.currentModule)[before.frame.point.pc]? = some (.control term))
    (nonlocal : ssaLocalBlock (.control term) = false)
    (transfer : FunctionTransfer runtime program before after writes) :
    ReferenceTransfer runtime program before after writes :=
  ⟨transfer, fun loaded localStep => by
    cases Option.some.inj (lookup.symm.trans loaded)
    rw [nonlocal] at localStep
    cases localStep⟩

/-- Carry each local definition step through one actual function activation. -/
inductive ReferenceRun (cfg : FunctionCfg) (runtime : Runtime World) (program : Program)
    (process : Process World) (args : List FullVal) (callers : List Continuation) :
    State World → Prop where
  | entry : ReferenceRun cfg runtime program process args callers
      { State.initial ⟨cfg.modAtom, cfg.entry⟩ process args with stack := callers }
  | take : ReferenceRun cfg runtime program process args callers before →
    ReferenceTransfer runtime program before after writes →
    cfg.edge before.frame.point.pc after.frame.point.pc writes →
    ReferenceRun cfg runtime program process args callers after

theorem ReferenceRun.functionRun {cfg : FunctionCfg} {runtime : Runtime World} {program : Program}
    {process : Process World} {args : List FullVal} {callers : List Continuation}
    {state : State World} (run : ReferenceRun cfg runtime program process args callers state) :
    FunctionRun cfg runtime program process args callers state := by
  induction run with
  | entry => exact .entry
  | take _ transfer edge ih => exact ih.take transfer.registers edge

def CfgSuccessor (cfg : FunctionCfg) (fromPc toPc : Nat) : Prop :=
  ∃ writes, cfg.edge fromPc toPc writes

private theorem ReferenceRun.last_transfer_or_avoids {cfg : FunctionCfg}
    {runtime : Runtime World} {program : Program} {process : Process World}
    {args : List FullVal} {callers : List Continuation} {state : State World}
    (run : ReferenceRun cfg runtime program process args callers state) (pc : Nat) :
    (∃ previous first writes,
      ReferenceRun cfg runtime program process args callers previous ∧
      first.frame.point.pc = pc ∧ ReferenceTransfer runtime program previous first writes ∧
      cfg.edge previous.frame.point.pc first.frame.point.pc writes ∧
      AvoidingSuffix cfg runtime program pc first state) ∨
      PathAvoids (CfgSuccessor cfg) pc cfg.entry state.frame.point.pc := by
  classical
  induction run with
  | entry => exact .inr .refl
  | @take before after writes reached takes edge ih =>
    by_cases atPc : after.frame.point.pc = pc
    · exact .inl ⟨before, after, writes, reached, atPc, takes, edge, .refl⟩
    · rcases ih with ⟨prior, first, earlierWrites, priorRun, recorded, transfer, earlierEdge, suffix⟩ | avoided
      · exact .inl ⟨prior, first, earlierWrites, priorRun, recorded, transfer, earlierEdge,
          suffix.tail ⟨⟨writes, takes.registers, edge⟩, atPc⟩⟩
      · exact .inr (avoided.tail ⟨⟨writes, edge⟩, atPc⟩)

private theorem FunctionRun.pc_path {cfg : FunctionCfg} {runtime : Runtime World} {program : Program}
    {process : Process World} {args : List FullVal} {callers : List Continuation} {state : State World}
    (run : FunctionRun cfg runtime program process args callers state) :
    Relation.ReflTransGen (CfgSuccessor cfg) cfg.entry state.frame.point.pc := by
  induction run with
  | entry => exact .refl
  | take _ _ edge ih => exact ih.tail ⟨_, edge⟩

private theorem AvoidingSuffix.contained {cfg : FunctionCfg} {runtime : Runtime World}
    {program : Program} {excluded : Nat} {earlier later : State World}
    (suffix : AvoidingSuffix cfg runtime program excluded earlier later)
    (closed : cfg.Closed) (initial : cfg.contains earlier.frame.point.pc) :
    cfg.contains later.frame.point.pc := by
  induction suffix with
  | refl => exact initial
  | tail _ step ih =>
    obtain ⟨⟨_, _, edge⟩, _⟩ := step
    exact closed.successor ih edge

private theorem AvoidingSuffix.unchanged {cfg : FunctionCfg} {runtime : Runtime World}
    {program : Program} {excluded slot : Nat} {earlier later : State World}
    (suffix : AvoidingSuffix cfg runtime program excluded earlier later)
    (closed : cfg.Closed) (initial : cfg.contains earlier.frame.point.pc)
    (noWrite : ∀ {fromPc toPc writes}, cfg.contains fromPc → cfg.edge fromPc toPc writes → toPc ≠ excluded →
      PathAvoids (CfgSuccessor cfg) excluded toPc later.frame.point.pc → slot ∉ writes) :
    later.frame.regs slot = earlier.frame.regs slot := by
  induction suffix with
  | refl => rfl
  | @tail previous next prior step ih =>
    obtain ⟨⟨writes, transfer, edge⟩, avoids⟩ := step
    have inside := AvoidingSuffix.contained prior closed initial
    exact (transfer.registers.unchanged slot (noWrite inside edge avoids .refl)).trans
      (ih fun earlierInside earlierEdge earlierAvoids remaining =>
        noWrite earlierInside earlierEdge earlierAvoids (remaining.tail ⟨⟨_, edge⟩, avoids⟩))

/-- Preserve the cache after the last visit to the representative's continuation. -/
private theorem available_on_avoiding_suffix {cfg : FunctionCfg}
    {runtime : Runtime World} {program : Program}
    {process : Process World} {args : List FullVal} {callers : List Continuation}
    {first use : State World} {representative : Nat} {op : Prim} {operands : List Operand}
    (closed : cfg.Closed)
    (reached : FunctionRun cfg runtime program process args callers first)
    (reachedUse : FunctionRun cfg runtime program process args callers use)
    (suffix : AvoidingSuffix cfg runtime program first.frame.point.pc first use)
    (cache : Available runtime cfg.modAtom first.frame.regs representative op operands)
    (dominatesUse : DominatesFrom (CfgSuccessor cfg) cfg.entry
      first.frame.point.pc use.frame.point.pc)
    (used : ∀ slot ∈ operands.flatMap operandSlots, ∃ pc, pc ≠ first.frame.point.pc ∧
      DominatesFrom (CfgSuccessor cfg) cfg.entry pc first.frame.point.pc ∧
      ∀ {fromPc toPc writes}, cfg.contains fromPc → cfg.edge fromPc toPc writes → slot ∈ writes → toPc = pc)
    (representativeWrites : ∀ {fromPc toPc writes}, cfg.contains fromPc →
      cfg.edge fromPc toPc writes → representative ∈ writes → toPc = first.frame.point.pc) :
    Available runtime use.currentModule use.frame.regs representative op operands := by
  obtain ⟨inputs, result, evaluatedProcess, read, stored, evaluated⟩ := cache.result
  have inFunction := reached.inFunction closed
  have unchangedResult := suffix.unchanged (slot := representative) closed inFunction
    (fun inside edge avoidsPc _ writes => avoidsPc (representativeWrites inside edge writes))
  have kept (slot : Nat) (member : slot ∈ operands.flatMap operandSlots) :
      use.frame.regs slot = first.frame.regs slot := by
    obtain ⟨pc, different, dominatesFirst, onlyWriter⟩ := used slot member
    refine suffix.unchanged closed inFunction fun inside edge _ rest writes => ?_
    have atWriter := onlyWriter inside edge writes
    exact operand_definition_requires_representative different (FunctionRun.pc_path reached)
      dominatesFirst dominatesUse (atWriter ▸ rest)
  have values := operands_read_of_agreement operands use.frame.regs first.frame.regs kept
  rw [reachedUse.inModule]
  exact ⟨⟨inputs, result, evaluatedProcess, values.trans read, unchangedResult.trans stored, evaluated⟩⟩

open BeamcCore.Opt
open Extracted.CoreToFullSsa (blockPc)
open Result

private theorem reference_walk_inside {cfg : FunctionCfg} {pc : Nat}
    (closed : cfg.Closed) (walk : Relation.ReflTransGen (CfgSuccessor cfg) cfg.entry pc) :
    cfg.contains pc := by
  induction walk with
  | refl => exact ⟨Nat.le_refl _, closed.entry⟩
  | tail _ step ih =>
    obtain ⟨_, edge⟩ := step
    exact closed.successor ih edge

theorem earlier_writer_dominates_continuation {program : Program} {f : ssa.SsaFunction}
    {base row index writer : Nat} {block : ssa.SsaBlock}
    (code : ReferenceFunctionCode program f base)
    (atBlock : f.blocks.val[row]? = some block) (inside : index < block.instrs.val.length)
    (reaches : Relation.ReflTransGen (CfgSuccessor code.cfg) base (blockPc f base row + index))
    (before : DominatesFrom (CfgSuccessor code.cfg) base writer (blockPc f base row + index)) :
    writer ≠ blockPc f base row + (index + 1) ∧
      DominatesFrom (CfgSuccessor code.cfg) base writer (blockPc f base row + (index + 1)) := by
  let instructionPc := blockPc f base row + index
  let continuation := blockPc f base row + (index + 1)
  have later : base < continuation := by
    by_cases entry : row = 0
    · simp [continuation, entry, Extracted.CoreToFullSsa.blockPc]
    · have below := Extracted.CoreToFullSsa.blockPc_pos (f := f) (base := base)
        (Nat.pos_of_ne_zero entry) (Nat.le_of_lt (List.getElem?_eq_some_iff.mp atBlock).1)
      dsimp only [continuation]
      omega
  rcases before with root | forced
  · exact ⟨fun equal => (Nat.ne_of_lt later) (root.symm.trans equal), .inl root⟩
  have predecessor {prior : Nat} (entryPath : PathAvoids (CfgSuccessor code.cfg) writer base prior)
      (next : CfgSuccessor code.cfg prior continuation) : prior = instructionPc := by
    have reachable := map_execution_path (right := CfgSuccessor code.cfg) (fun e => e.1) entryPath
    obtain ⟨_, edge⟩ := next
    exact code.instruction_predecessor atBlock inside (reference_walk_inside code.closed reachable) edge
  refine ⟨?_, .inr ?_⟩
  · intro same
    rcases first_arrival_or_avoidance (excluded := writer) reaches with safe | ⟨prior, safe, edge⟩
    · exact forced safe
    · have toContinuation : CfgSuccessor code.cfg prior continuation := by
        dsimp [continuation]
        rwa [← same]
      have known := predecessor safe toContinuation
      apply forced
      change PathAvoids (CfgSuccessor code.cfg) writer base instructionPc
      rwa [← known]
  · have excludes : ∀ dst, PathAvoids (CfgSuccessor code.cfg) writer base dst →
        dst = continuation → False := by
      intro dst route same
      cases route with
      | refl => exact (Nat.ne_of_lt later) same
      | tail prior step =>
        have known := predecessor prior (same ▸ step.1)
        apply forced
        change PathAvoids (CfgSuccessor code.cfg) writer base instructionPc
        rwa [← known]
    exact fun route => excludes continuation route rfl

/-- The most recent successful execution of a dominating primitive still
has the operands and result observed at this reference point. -/
theorem ReferenceFunctionCode.cached_at_dominated_use {program : Program} {f : ssa.SsaFunction}
    {base : Nat} {repRow repIndex : Std.U32}
    {repBlock : ssa.SsaBlock} {source : ssa.SsaInstr}
    {representative : ssa.ValId} {body : PrimBlock}
    {runtime : Runtime World} {process : Process World} {args : List FullVal}
    {callers : List Continuation} {state : State World}
    (code : ReferenceFunctionCode program f base)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (verifierEdgesFit : ∀ verifierGraph, ssa.verify.build_segments f = ok verifierGraph →
      verifierGraph.slist.val.length < 2 ^ 32)
    (atRepresentative : f.blocks.val[repRow.val]? = some repBlock)
    (atSource : repBlock.instrs.val[repIndex.val]? = some source)
    (translated : Extracted.CoreToFullSsa.instr f base code.entry.params.val source code.link =
      some (.prim body))
    (defines : representative ∈ verifierDestinations source)
    (destination : body.replacements = [Extracted.CoreToFullSsa.slot code.entry.params.val representative])
    (numberable : body.op.valueNumberable = true)
    (reads : ReadsVerifierOperands source code.entry.params.val body.args)
    (necessary : ¬ PathAvoids (CfgSuccessor code.cfg)
      (blockPc f base repRow.val + (repIndex.val + 1)) base state.frame.point.pc)
    (run : ReferenceRun code.cfg runtime program process args callers state) :
    Available runtime state.currentModule state.frame.regs
      (Extracted.CoreToFullSsa.slot code.entry.params.val representative) body.op body.args := by
  let continuation := blockPc f base repRow.val + (repIndex.val + 1)
  obtain ⟨previous, first, writes, priorRun, firstAt, transfer, edge, suffix⟩ :=
    (run.last_transfer_or_avoids continuation).resolve_right necessary
  let reached := priorRun.functionRun
  have repInside := (List.getElem?_eq_some_iff.mp atSource).1
  have beforeAt : previous.frame.point.pc = blockPc f base repRow.val + repIndex.val := by
    rw [firstAt] at edge
    exact code.instruction_predecessor atRepresentative repInside (reached.inFunction code.closed) edge
  have writerAt : ReferenceWriteSite f base representative continuation :=
    ReferenceWriteSite.instruction atRepresentative atSource defines
  let row := UScalar.cast .Usize repRow
  let column := UScalar.cast .Usize repIndex
  have sameRow : row.val = repRow.val := BeamcProofs.Ssa.cast_usize _
  have sameColumn : column.val = repIndex.val := BeamcProofs.Ssa.cast_usize _
  have rowIn : row.val < f.blocks.val.length := sameRow.symm ▸ (List.getElem?_eq_some_iff.mp atRepresentative).1
  have readBlock : f.blocks.val[row.val]? = some repBlock := by rwa [sameRow]
  have blockEqual : f.blocks.val[row.val] = repBlock := (List.getElem?_eq_some_iff.mp readBlock).2
  have columnIn : column.val < f.blocks.val[row.val].instrs.val.length := by rwa [blockEqual, sameColumn]
  have readInstruction : f.blocks.val[row.val].instrs.val[column.val]? = some source := by
    rwa [blockEqual, sameColumn]
  have instructionEqual : f.blocks.val[row.val].instrs.val[column.val] = source :=
    (List.getElem?_eq_some_iff.mp readInstruction).2
  obtain ⟨_, _, _, _, _, checked⟩ := accepted.dom
  obtain ⟨operands, _, _, _, collected, _, _, _, _⟩ := (checked row rowIn).2 column columnIn
  have enumerated : ssa.verify.instr_uses source (alloc.vec.Vec.new ssa.ValId) = ok operands :=
    instructionEqual ▸ collected
  have reaches : Relation.ReflTransGen (CfgSuccessor code.cfg) base (blockPc f base repRow.val + repIndex.val) :=
    by rw [← beforeAt]; exact FunctionRun.pc_path reached
  have preserved : ∀ slot ∈ body.args.flatMap operandSlots,
      ∃ writer value, slot = Extracted.CoreToFullSsa.slot code.entry.params.val value ∧
        ReferenceWriteSite f base value writer ∧ writer ≠ continuation ∧
        DominatesFrom (CfgSuccessor code.cfg) base writer continuation := by
    intro slot member
    obtain ⟨value, read, whose⟩ := reads enumerated slot member
    obtain ⟨writer, writeSite, dominates⟩ :=
      code.verified_operand_writer accepted fits verifierEdgesFit row rowIn column columnIn collected read
    rw [sameRow, sameColumn] at dominates
    obtain ⟨different, before⟩ := earlier_writer_dominates_continuation
      code atRepresentative repInside reaches dominates
    exact ⟨writer, value, whose, writeSite, different, before⟩
  have fresh : Extracted.CoreToFullSsa.slot code.entry.params.val representative ∉ body.args.flatMap operandSlots := by
    intro shared
    obtain ⟨writer, value, equal, writeSite, different, _⟩ := preserved _ shared
    obtain rfl := Extracted.CoreToFullSsa.slot_injective code.entry.params.val equal
    exact different (writeSite.unique (verified_unique_destinations accepted fits) writerAt)
  obtain ⟨actual, placed, lowered⟩ := code.instruction_at atRepresentative atSource
  have moduleAt : previous.currentModule = f.mod_atom.val := reached.inModule
  have sourceCode : (program.blocks previous.currentModule)[previous.frame.point.pc]? = some (.prim body) := by
    rw [moduleAt, beforeAt, placed, Option.some.inj (lowered.symm.trans translated)]
  obtain ⟨_, noHandlers, localStep⟩ := transfer.primitive sourceCode
  have advances : first.frame.point.pc = previous.frame.point.pc + 1 := by
    rw [firstAt, beforeAt]
    dsimp [continuation]
    omega
  have cached := (code.available_after_local_definition atRepresentative atSource translated beforeAt
    moduleAt advances destination noHandlers numberable fresh localStep).1
  let firstRun := reached.take transfer.registers edge
  rw [firstRun.inModule] at cached
  have avoiding : AvoidingSuffix code.cfg runtime program first.frame.point.pc first state := by
    rw [firstAt]
    exact suffix
  apply available_on_avoiding_suffix code.closed firstRun run.functionRun avoiding cached
  · refine .inr ?_
    rwa [firstAt]
  · intro slot member
    obtain ⟨writer, value, rfl, site, different, before⟩ := preserved slot member
    rw [firstAt]
    exact ⟨writer, different, before, fun inside edge written => code.write_only_at accepted fits site inside edge written⟩
  · rw [firstAt]
    exact fun inside edge written => code.write_only_at accepted fits writerAt inside edge written

/-- A production availability test and the accepted SSA operands keep the
representative's successful value available at the indicated reference use. -/
theorem ReferenceFunctionCode.cached_at_gvn_use {program : Program} {f : ssa.SsaFunction}
    {base : Nat} {graph : opt.cfg.SegCfg} {repRow repIndex useRow useIndex : Std.U32}
    {repBlock useBlock : ssa.SsaBlock} {source : ssa.SsaInstr}
    {representative : ssa.ValId} {body : PrimBlock}
    {runtime : Runtime World} {process : Process World} {args : List FullVal}
    {callers : List Continuation} {state : State World}
    (code : ReferenceFunctionCode program f base)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f)
    (built : opt.cfg.build_seg f = ok graph)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (gvnEdgesFit : SegmentEdgesFit f graph)
    (verifierEdgesFit : ∀ verifierGraph, ssa.verify.build_segments f = ok verifierGraph →
      verifierGraph.slist.val.length < 2 ^ 32)
    (atRepresentative : f.blocks.val[repRow.val]? = some repBlock)
    (atSource : repBlock.instrs.val[repIndex.val]? = some source)
    (translated : Extracted.CoreToFullSsa.instr f base code.entry.params.val source code.link =
      some (.prim body))
    (defines : representative ∈ verifierDestinations source)
    (destination : body.replacements = [Extracted.CoreToFullSsa.slot code.entry.params.val representative])
    (numberable : body.op.valueNumberable = true)
    (reads : ReadsVerifierOperands source code.entry.params.val body.args)
    (atUse : f.blocks.val[useRow.val]? = some useBlock)
    (useInside : useIndex.val < useBlock.instrs.val.length)
    (available : graph.available f (.Instr repRow repIndex) useRow useIndex = ok true)
    (located : state.frame.point.pc = blockPc f base useRow.val + useIndex.val)
    (run : ReferenceRun code.cfg runtime program process args callers state) :
    Available runtime state.currentModule state.frame.regs
      (Extracted.CoreToFullSsa.slot code.entry.params.val representative) body.op body.args := by
  have necessary : ¬ PathAvoids (CfgSuccessor code.cfg)
      (blockPc f base repRow.val + (repIndex.val + 1)) base state.frame.point.pc := by
    rw [located]
    exact code.available_dominates_pc built fits gvnEdgesFit atUse useInside available
  exact code.cached_at_dominated_use accepted fits verifierEdgesFit atRepresentative atSource
    translated defines destination numberable reads necessary run

/-- A concrete local machine step provides the register transfer at its actual CFG edge. -/
theorem ReferenceRun.local_transfer {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {runtime : Runtime World} {initial : Process World} {args : List FullVal} {callers : List Continuation}
    {before after : State World} {trace : Trace}
    (code : ReferenceFunctionCode program f base)
    (run : ReferenceRun code.cfg runtime program initial args callers before)
    (noHandlers : before.frame.handlers = [])
    (takes : ssaLocalStep runtime program before = .next trace after) :
    ∃ writes, ReferenceTransfer runtime program before after writes ∧
      code.cfg.edge before.frame.point.pc after.frame.point.pc writes := by
  have moduleAt : before.currentModule = f.mod_atom.val := run.functionRun.inModule
  have handlers : ∀ h ∈ before.frame.handlers, h.target ∈ ([] : List Nat) := by simp [noHandlers]
  have inside := run.functionRun.inFunction code.closed
  have notPeek : ∀ message flag, (program.blocks f.mod_atom.val)[before.frame.point.pc]? ≠
      some (.ext (.recvPeek message flag)) := by
    intro message flag found
    change base ≤ before.frame.point.pc ∧ before.frame.point.pc < base + code.compiled.size at inside
    have offset : before.frame.point.pc - base < code.compiled.size := by omega
    have read := code.codeRead (before.frame.point.pc - base) offset
    rw [show base + (before.frame.point.pc - base) = before.frame.point.pc by omega, found] at read
    exact Extracted.CoreToFullSsa.function_not_ext code.lowered _ (Array.mem_of_getElem? read.symm) _ rfl
  obtain ⟨writes, edge, effect⟩ := FunctionCfg.ofProgram_step runtime program
    f.mod_atom.val base (base + code.compiled.size) [] moduleAt notPeek handlers takes
  exact ⟨writes, ReferenceTransfer.localStep takes effect noHandlers, edge⟩

theorem ReferenceRun.take_local {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {runtime : Runtime World} {initial : Process World} {args : List FullVal} {callers : List Continuation}
    {before after : State World} {trace : Trace}
    (code : ReferenceFunctionCode program f base)
    (run : ReferenceRun code.cfg runtime program initial args callers before)
    (noHandlers : before.frame.handlers = [])
    (takes : ssaLocalStep runtime program before = .next trace after) :
    ReferenceRun code.cfg runtime program initial args callers after := by
  obtain ⟨writes, transfer, edge⟩ := run.local_transfer code noHandlers takes
  exact run.take transfer edge

/-- The saved call instruction determines the CFG edge and register writes of
a returning activation. -/
theorem ReferenceRun.return_transfer {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {runtime : Runtime World} {initial : Process World} {args : List FullVal} {callers : List Continuation}
    {before after callee : State World} {trace : Trace} {saved : Continuation}
    {term : Term} {values : List FullVal}
    (code : ReferenceFunctionCode program f base)
    (run : ReferenceRun code.cfg runtime program initial args callers before)
    (lookup : (program.blocks before.currentModule)[before.frame.point.pc]? = some (.control term))
    (nonlocal : ssaLocalBlock (.control term) = false)
    (continuation : (before.frame.point.pc + 1, saved.workerDsts.getD [saved.dst]) ∈
      controlSuccessors before.frame.point.pc [] term)
    (stack : callee.stack = saved :: before.stack)
    (frame : saved.frame = before.advance.frame)
    (returned : returnValues callee values = .next trace after) :
    ∃ writes, ReferenceTransfer runtime program before after writes ∧
      code.cfg.edge before.frame.point.pc after.frame.point.pc writes := by
  have moduleAt : before.currentModule = f.mod_atom.val := run.functionRun.inModule
  rw [moduleAt] at lookup
  have point := congrArg Point.pc (returnValues_register_effect _ _ stack returned).1
  rw [frame] at point
  change after.frame.point.pc = before.frame.point.pc + 1 at point
  refine ⟨_, ReferenceTransfer.controlStep (moduleAt.symm ▸ lookup) nonlocal
    (.resumed stack frame returned), ?_⟩
  change (after.frame.point.pc, saved.workerDsts.getD [saved.dst]) ∈
    (FunctionCfg.ofProgram program f.mod_atom.val base (base + code.compiled.size) []).successors
      before.frame.point.pc
  simpa only [FunctionCfg.ofProgram, lookup, point] using continuation


theorem ReferenceRun.resume_call {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {runtime : Runtime World} {initial : Process World} {args : List FullVal} {callers : List Continuation}
    {before after callee : State World} {trace : Trace} {saved : Continuation}
    {term : Term} {values : List FullVal}
    (code : ReferenceFunctionCode program f base)
    (run : ReferenceRun code.cfg runtime program initial args callers before)
    (lookup : (program.blocks before.currentModule)[before.frame.point.pc]? = some (.control term))
    (nonlocal : ssaLocalBlock (.control term) = false)
    (continuation : (before.frame.point.pc + 1, saved.workerDsts.getD [saved.dst]) ∈
      controlSuccessors before.frame.point.pc [] term)
    (stack : callee.stack = saved :: before.stack)
    (frame : saved.frame = before.advance.frame)
    (returned : returnValues callee values = .next trace after) :
    ReferenceRun code.cfg runtime program initial args callers after := by
  obtain ⟨writes, transfer, edge⟩ :=
    run.return_transfer code lookup nonlocal continuation stack frame returned
  exact run.take transfer edge

/-- Dominance composes along the same function entry. -/
theorem DominatesFrom.trans {Node : Type} {edge : Node → Node → Prop}
    {entry first second use : Node}
    (before : DominatesFrom edge entry first second)
    (after : DominatesFrom edge entry second use) :
    DominatesFrom edge entry first use := by
  rcases before with root | forcesFirst
  · exact .inl root
  rcases after with root | forcesSecond
  · exact False.elim (forcesFirst (root.symm ▸ (Relation.ReflTransGen.refl :
      PathAvoids edge first entry entry)))
  refine .inr fun avoidsFirst => ?_
  rcases first_arrival_or_avoidance (excluded := second) avoidsFirst with avoidsBoth | found
  · exact forcesSecond (map_execution_path (fun step => ⟨step.1.1, step.2⟩) avoidsBoth)
  · obtain ⟨previous, prefixPath, reachesSecond⟩ := found
    exact forcesFirst ((map_execution_path (fun step => step.1) prefixPath).tail reachesSecond)

/-- The last committed definition and the operand that dominates it both
retain their values at a dominated use of that definition. -/
theorem ReferenceFunctionCode.relate_reads_after_write {program : Program} {f : ssa.SsaFunction}
    {base originalPc representativePc : Nat} {original representative : ssa.ValId}
    (code : ReferenceFunctionCode program f base)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (originalSite : ReferenceWriteSite f base original originalPc)
    (representativeSite : ReferenceWriteSite f base representative representativePc)
    (isInstruction : originalPc ≠ base)
    (repEarlier : DominatesFrom (CfgSuccessor code.cfg) base representativePc originalPc)
    {runtime : Runtime World} {related : Option FullVal → Option FullVal → Prop}
    (agrees : ∀ {process args callers state},
      ReferenceRun code.cfg runtime program process args callers state →
      state.frame.point.pc = originalPc →
      related (state.frame.regs (Extracted.CoreToFullSsa.slot code.entry.params.val original))
        (state.frame.regs (Extracted.CoreToFullSsa.slot code.entry.params.val representative)))
    {process : Process World} {args : List FullVal} {callers : List Continuation} {state : State World}
    (run : ReferenceRun code.cfg runtime program process args callers state)
    (readAfter : DominatesFrom (CfgSuccessor code.cfg) base originalPc state.frame.point.pc) :
    related (state.frame.regs (Extracted.CoreToFullSsa.slot code.entry.params.val original))
      (state.frame.regs (Extracted.CoreToFullSsa.slot code.entry.params.val representative)) := by
  have required := readAfter.resolve_left isInstruction
  obtain ⟨previous, first, writes, priorRun, firstAt, transfer, edge, suffix⟩ :=
    (run.last_transfer_or_avoids originalPc).resolve_right required
  have firstRun := priorRun.take transfer edge
  have inFunction := firstRun.functionRun.inFunction code.closed
  have originalKept := suffix.unchanged code.closed inFunction
    (fun inside edge avoids _ atSlot => avoids (code.write_only_at accepted fits originalSite inside edge atSlot))
  have representativeKept := suffix.unchanged code.closed inFunction
    (fun inside edge avoids afterRep atSlot => by
      have atRep := code.write_only_at accepted fits representativeSite inside edge atSlot
      by_cases same : representativePc = originalPc
      · exact avoids (atRep.trans same)
      have reachable : Relation.ReflTransGen (CfgSuccessor code.cfg) base originalPc := by
        rw [← firstAt]
        exact FunctionRun.pc_path firstRun.functionRun
      exact operand_definition_requires_representative same reachable repEarlier readAfter
        (atRep ▸ afterRep))
  rw [originalKept, representativeKept]
  exact agrees firstRun firstAt


/-- Equality established at the original write holds at every dominated read. -/
theorem ReferenceFunctionCode.read_alias_of_write {program : Program} {f : ssa.SsaFunction}
    {base originalPc representativePc : Nat} {original representative : ssa.ValId}
    (code : ReferenceFunctionCode program f base)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (originalSite : ReferenceWriteSite f base original originalPc)
    (representativeSite : ReferenceWriteSite f base representative representativePc)
    (isInstruction : originalPc ≠ base)
    (repEarlier : DominatesFrom (CfgSuccessor code.cfg) base representativePc originalPc)
    {runtime : Runtime World}
    (agrees : ∀ {process args callers state},
      ReferenceRun code.cfg runtime program process args callers state →
      state.frame.point.pc = originalPc →
      state.frame.regs (Extracted.CoreToFullSsa.slot code.entry.params.val original) =
        state.frame.regs (Extracted.CoreToFullSsa.slot code.entry.params.val representative))
    {process : Process World} {args : List FullVal} {callers : List Continuation} {state : State World}
    (run : ReferenceRun code.cfg runtime program process args callers state)
    (readAfter : DominatesFrom (CfgSuccessor code.cfg) base originalPc state.frame.point.pc) :
    state.frame.regs (Extracted.CoreToFullSsa.slot code.entry.params.val original) =
      state.frame.regs (Extracted.CoreToFullSsa.slot code.entry.params.val representative) :=
  code.relate_reads_after_write accepted fits originalSite representativeSite isInstruction
    repEarlier agrees run readAfter

/-- A numbered primitive can replay a cached result of another expression
when their evaluations agree in the current registers. -/
theorem Available.of_equal_evaluation {runtime : Runtime World} {state : State World}
    {representative : Nat} {cachedOp op : Prim} {cachedArgs operands : List Operand}
    (cached : Available runtime state.currentModule state.frame.regs representative cachedOp cachedArgs)
    (numbered : cachedOp.valueNumberable = true)
    (same : evaluateExpression runtime state.currentModule state.process state.frame.regs (cachedOp, cachedArgs) =
      evaluateExpression runtime state.currentModule state.process state.frame.regs (op, operands)) :
    Available runtime state.currentModule state.frame.regs representative op operands := by
  obtain ⟨arguments, value, process, inputs, stored, checked⟩ := cached.result
  have replay := cachedOp.replay_numbered_success numbered runtime state.currentModule
    process state.process arguments [value] checked
  have known : evaluateExpression runtime state.currentModule state.process state.frame.regs (cachedOp, cachedArgs) =
      some (.values [value] state.process []) := by
    simp [evaluateExpression, inputs, replay]
  rw [same] at known
  unfold evaluateExpression at known
  cases reads : operands.mapM (Operand.read state.frame.regs) with
  | none => simp [reads] at known
  | some values =>
    have result : op.eval runtime state.currentModule state.process values =
      .values [value] state.process [] := by simpa [reads] using known
    exact ⟨⟨values, value, state.process, reads, stored, result⟩⟩

/-- The source machine stores the available value in the duplicate's slot
while retaining its representative's slot. -/
theorem Available.duplicate_write {runtime : Runtime World} {program : Program}
    {before after : State World} {body : PrimBlock} {destination representative : Nat} {trace : Trace}
    (cached : Available runtime before.currentModule before.frame.regs representative body.op body.args)
    (numbered : body.op.valueNumberable = true)
    (atInstruction : (program.blocks before.currentModule)[before.frame.point.pc]? = some (.prim body))
    (outputs : body.replacements = [destination])
    (takes : ssaLocalStep runtime program before = .next trace after) :
    after.frame.regs destination = after.frame.regs representative := by
  obtain ⟨actual, _, _, _⟩ := scopedStep_next.mp takes
  have executes : execPrim runtime before body = .next trace after := by
    simpa only [FullSsa.step, atInstruction, FullSsa.exec] using actual
  obtain ⟨arguments, value, process, inputs, stored, checked⟩ := cached.result
  have replay := body.op.replay_numbered_success numbered runtime before.currentModule
    process before.process arguments [value] checked
  simp only [execPrim, inputs, replay, outputs, bindResults] at executes
  change TracedStep.next [] (before.advance.withRegs (before.frame.regs.write destination value)) =
    .next trace after at executes
  obtain ⟨_, rfl⟩ := TracedStep.next.inj executes
  change (before.frame.regs.write destination value) destination =
    (before.frame.regs.write destination value) representative
  simp [RegFile.write, stored]

/-- A value is in scope where its unique source write dominates the PC. -/
def ReferenceValueInScope {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) (value : ssa.ValId) (pc : Nat) : Prop :=
  ∃ writer, ReferenceWriteSite f base value writer ∧
    DominatesFrom (CfgSuccessor code.cfg) base writer pc

/-- An alias preserves the contents of the source slot at every reference
state where the source definition is in scope. It also puts the representative
in scope there, so these facts can be composed through alias chains. -/
structure ReferenceValueAlias {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) (runtime : Runtime World)
    (source target : ssa.ValId) : Prop where
  inScope : ∀ pc, ReferenceValueInScope code source pc → ReferenceValueInScope code target pc
  sameValue : ∀ {process args callers state},
    ReferenceRun code.cfg runtime program process args callers state →
    ReferenceValueInScope code source state.frame.point.pc →
    state.frame.regs (Extracted.CoreToFullSsa.slot code.entry.params.val source) =
      state.frame.regs (Extracted.CoreToFullSsa.slot code.entry.params.val target)

theorem ReferenceValueAlias.refl {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {runtime : Runtime World} (source : ssa.ValId) :
    ReferenceValueAlias code runtime source source :=
  ⟨fun _ valid => valid, fun _ _ => rfl⟩

theorem ReferenceValueAlias.trans {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {runtime : Runtime World}
    {source middle target : ssa.ValId} (first : ReferenceValueAlias code runtime source middle)
    (thenAlias : ReferenceValueAlias code runtime middle target) :
    ReferenceValueAlias code runtime source target :=
  ⟨fun pc valid => thenAlias.inScope pc (first.inScope pc valid),
    fun run valid => (first.sameValue run valid).trans (thenAlias.sameValue run (first.inScope _ valid))⟩

/-- An actual duplicate write establishes a sound alias for all later
reads authorized by verifier dominance. -/
theorem ReferenceValueAlias.of_write {program : Program} {f : ssa.SsaFunction} {base first second : Nat}
    {code : ReferenceFunctionCode program f base} {runtime : Runtime World}
    {source target : ssa.ValId}
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (sourceSite : ReferenceWriteSite f base source second) (targetSite : ReferenceWriteSite f base target first)
    (isInstruction : second ≠ base)
    (earlier : DominatesFrom (CfgSuccessor code.cfg) base first second)
    (agrees : ∀ {process args callers state},
      ReferenceRun code.cfg runtime program process args callers state →
      state.frame.point.pc = second →
      state.frame.regs (Extracted.CoreToFullSsa.slot code.entry.params.val source) =
        state.frame.regs (Extracted.CoreToFullSsa.slot code.entry.params.val target)) :
    ReferenceValueAlias code runtime source target := by
  have unique := verified_unique_destinations accepted fits
  have atSource {pc} (valid : ReferenceValueInScope code source pc) :
      DominatesFrom (CfgSuccessor code.cfg) base second pc := by
    obtain ⟨writer, recorded, dominates⟩ := valid
    exact recorded.unique unique sourceSite ▸ dominates
  exact ⟨fun pc valid => ⟨first, targetSite, earlier.trans (atSource valid)⟩,
    fun run valid => code.read_alias_of_write accepted fits sourceSite targetSite
      isInstruction earlier agrees run (atSource valid)⟩


/-- Every operand of the lowered primitive is within the scope certified by
the verifier at the corresponding source instruction. -/
theorem ReferenceFunctionCode.keyed_reads_in_scope {program : Program} {f : ssa.SsaFunction}
    {base : Nat} {args : List Operand}
    (code : ReferenceFunctionCode program f base)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (row : Std.Usize) (rowInside : row.val < f.blocks.val.length)
    (column : Std.Usize) (columnInside : column.val < f.blocks.val[row.val].instrs.val.length)
    (reads : ReadsVerifierOperands f.blocks.val[row.val].instrs.val[column.val] code.entry.params.val args)
    {id : ssa.ValId} (member : Extracted.CoreToFullSsa.operand code.entry.params.val id ∈ args) :
    ReferenceValueInScope code id (blockPc f base row.val + column.val) := by
  obtain ⟨_, _, _, _, _, checked⟩ := accepted.dom
  obtain ⟨operands, _, _, _, collected, _, _, _, _⟩ := (checked row rowInside).2 column columnInside
  have belongs : Extracted.CoreToFullSsa.slot code.entry.params.val id ∈ args.flatMap operandSlots := by
    apply List.mem_flatMap.mpr
    exact ⟨_, member, by simp [Extracted.CoreToFullSsa.operand, operandSlots]⟩
  obtain ⟨value, used, same⟩ := reads collected _ belongs
  obtain rfl := Extracted.CoreToFullSsa.slot_injective code.entry.params.val same
  exact code.verified_operand_writer accepted fits edgesFit row rowInside column columnInside collected used

/-- A slot in scope at an instruction remains in scope at any point forced
through that instruction's successful continuation. A continuation in the
middle of a lowered block has just its sequential predecessor. -/
theorem ReferenceFunctionCode.scope_through_continuation {program : Program} {f : ssa.SsaFunction}
    {base row index use : Nat} {value : ssa.ValId} {block : ssa.SsaBlock}
    (code : ReferenceFunctionCode program f base)
    (atBlock : f.blocks.val[row]? = some block) (inside : index < block.instrs.val.length)
    (scope : ReferenceValueInScope code value (blockPc f base row + index))
    (forced : DominatesFrom (CfgSuccessor code.cfg) base (blockPc f base row + (index + 1)) use) :
    ReferenceValueInScope code value use := by
  obtain ⟨writer, written, before⟩ := scope
  refine ⟨writer, written, DominatesFrom.trans ?_ forced⟩
  rcases before with atEntry | noBypass
  · exact .inl atEntry
  refine .inr ?_
  let continuation := blockPc f base row + (index + 1)
  have later : base < continuation := by
    by_cases entry : row = 0
    · simp [continuation, entry, Extracted.CoreToFullSsa.blockPc]
    · have below := Extracted.CoreToFullSsa.blockPc_pos (f := f) (base := base)
        (Nat.pos_of_ne_zero entry) (Nat.le_of_lt (List.getElem?_eq_some_iff.mp atBlock).1)
      dsimp only [continuation]
      omega
  have impossible {pc : Nat} (avoids : PathAvoids (CfgSuccessor code.cfg) writer base pc)
      (atContinuation : pc = continuation) : False := by
    cases avoids with
    | refl => exact (Nat.ne_of_lt later) atContinuation
    | tail prefixPath last =>
      have reachable := map_execution_path (right := CfgSuccessor code.cfg) (fun edge => edge.1) prefixPath
      obtain ⟨_, edge⟩ := last.1
      rw [atContinuation] at edge
      have predecessor := code.instruction_predecessor atBlock inside
        (reference_walk_inside code.closed reachable) edge
      exact noBypass (predecessor ▸ prefixPath)
  exact fun avoids => impossible avoids rfl


theorem instruction_continuation_after_base {f : ssa.SsaFunction} {base row index : Nat}
    (inside : row < f.blocks.val.length) :
    base < blockPc f base row + (index + 1) := by
  cases row with
  | zero => simp [Extracted.CoreToFullSsa.blockPc]
  | succ row =>
    have later := Extracted.CoreToFullSsa.blockPc_pos (f := f) (base := base)
      (Nat.succ_pos row) (Nat.le_of_lt inside)
    exact later.trans_le (Nat.le_add_right _ _)

/-- A reached post-instruction continuation comes from its actual sequential
execution in the same reference activation. -/
theorem ReferenceRun.at_instruction_continuation {program : Program} {f : ssa.SsaFunction}
    {base row index : Nat} {block : ssa.SsaBlock} {runtime : Runtime World}
    {process : Process World} {args : List FullVal} {callers : List Continuation} {state : State World}
    (code : ReferenceFunctionCode program f base)
    (atBlock : f.blocks.val[row]? = some block) (inside : index < block.instrs.val.length)
    (run : ReferenceRun code.cfg runtime program process args callers state)
    (located : state.frame.point.pc = blockPc f base row + (index + 1)) :
    ∃ previous writes, ReferenceRun code.cfg runtime program process args callers previous ∧
      previous.frame.point.pc = blockPc f base row + index ∧
      ReferenceTransfer runtime program previous state writes := by
  cases run with
  | entry =>
    have later := instruction_continuation_after_base (base := base) (index := index)
      (List.getElem?_eq_some_iff.mp atBlock).1
    exact (Nat.ne_of_lt later located).elim
  | take prior transfer edge =>
    rw [located] at edge
    have predecessor := code.instruction_predecessor atBlock inside
      (prior.functionRun.inFunction code.closed) edge
    exact ⟨_, _, prior, predecessor, transfer⟩

end BeamcProofs.Opt.FullPassSound.Gvn
