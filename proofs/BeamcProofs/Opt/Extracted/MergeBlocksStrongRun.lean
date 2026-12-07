import BeamcProofs.Opt.Extracted.MergeBlocksEntry
/-
  Slot stability along strong reference runs.

  `StrongRun` is `Gvn.ReferenceRun` over `StrongTransfer`. Every strong run is
  a reference run, so the verifier's write-site and dominance facts apply. The
  extra precision is in the premise: a value relation only has to hold at
  the actual write, reached by a strong transfer.
  `strong_relate_reads_after_write` is `Gvn.ReferenceFunctionCode.relate_reads_after_write`
  with that premise, re-proved over strong runs.
-/

namespace BeamcProofs.Opt.Extracted.MergeBlocksEntry

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn

variable {World : Type}

/-- A reference activation whose every transfer is strong. -/
inductive StrongRun (cfg : FunctionCfg) (runtime : Runtime World) (program : Program)
    (process : Process World) (args : List FullVal) (callers : List Continuation) :
    State World → Prop where
  | entry : StrongRun cfg runtime program process args callers
      { State.initial ⟨cfg.modAtom, cfg.entry⟩ process args with stack := callers }
  | take : StrongRun cfg runtime program process args callers before →
    StrongTransfer runtime program before after writes →
    cfg.edge before.frame.point.pc after.frame.point.pc writes →
    StrongRun cfg runtime program process args callers after

theorem StrongRun.reference {cfg : FunctionCfg} {runtime : Runtime World} {program : Program}
    {process : Process World} {args : List FullVal} {callers : List Continuation}
    {state : State World} (run : StrongRun cfg runtime program process args callers state) :
    ReferenceRun cfg runtime program process args callers state := by
  induction run with
  | entry => exact .entry
  | take _ transfer edge ih => exact ih.take transfer.1 edge

private def Avoiding (cfg : FunctionCfg) (runtime : Runtime World) (program : Program)
    (excluded : Nat) (earlier later : State World) : Prop :=
  Relation.ReflTransGen (fun source target =>
    (∃ writes, FunctionTransfer runtime program source target writes ∧
      cfg.edge source.frame.point.pc target.frame.point.pc writes) ∧
    target.frame.point.pc ≠ excluded) earlier later

private theorem StrongRun.last_write_or_avoids {cfg : FunctionCfg}
    {runtime : Runtime World} {program : Program} {process : Process World}
    {args : List FullVal} {callers : List Continuation} {state : State World}
    (run : StrongRun cfg runtime program process args callers state) (pc : Nat) :
    (∃ previous first writes,
      StrongRun cfg runtime program process args callers previous ∧
      first.frame.point.pc = pc ∧ StrongTransfer runtime program previous first writes ∧
      cfg.edge previous.frame.point.pc first.frame.point.pc writes ∧
      Avoiding cfg runtime program pc first state) ∨
      PathAvoids (CfgSuccessor cfg) pc cfg.entry state.frame.point.pc := by
  classical
  induction run with
  | entry => exact .inr .refl
  | @take before after writes reached takes edge ih =>
    by_cases atPc : after.frame.point.pc = pc
    · exact .inl ⟨before, after, writes, reached, atPc, takes, edge, .refl⟩
    · rcases ih with ⟨prior, first, earlierWrites, priorRun, recorded, transfer, earlierEdge, suffix⟩ | avoided
      · exact .inl ⟨prior, first, earlierWrites, priorRun, recorded, transfer, earlierEdge,
          suffix.tail ⟨⟨writes, takes.1.registers, edge⟩, atPc⟩⟩
      · exact .inr (avoided.tail ⟨⟨writes, edge⟩, atPc⟩)

theorem strong_function_pc_path {cfg : FunctionCfg} {runtime : Runtime World} {program : Program}
    {process : Process World} {args : List FullVal} {callers : List Continuation} {state : State World}
    (run : FunctionRun cfg runtime program process args callers state) :
    Relation.ReflTransGen (CfgSuccessor cfg) cfg.entry state.frame.point.pc := by
  induction run with
  | entry => exact .refl
  | take _ _ edge ih => exact ih.tail ⟨_, edge⟩

private theorem Avoiding.contained {cfg : FunctionCfg} {runtime : Runtime World}
    {program : Program} {excluded : Nat} {earlier later : State World}
    (suffix : Avoiding cfg runtime program excluded earlier later)
    (closed : cfg.Closed) (initial : cfg.contains earlier.frame.point.pc) :
    cfg.contains later.frame.point.pc := by
  induction suffix with
  | refl => exact initial
  | tail _ step ih =>
    obtain ⟨⟨_, _, edge⟩, _⟩ := step
    exact closed.successor ih edge

private theorem Avoiding.unchanged {cfg : FunctionCfg} {runtime : Runtime World}
    {program : Program} {excluded slot : Nat} {earlier later : State World}
    (suffix : Avoiding cfg runtime program excluded earlier later)
    (closed : cfg.Closed) (initial : cfg.contains earlier.frame.point.pc)
    (noWrite : ∀ {fromPc toPc writes}, cfg.contains fromPc → cfg.edge fromPc toPc writes → toPc ≠ excluded →
      PathAvoids (CfgSuccessor cfg) excluded toPc later.frame.point.pc → slot ∉ writes) :
    later.frame.regs slot = earlier.frame.regs slot := by
  induction suffix with
  | refl => rfl
  | @tail previous next prior step ih =>
    obtain ⟨⟨writes, transfer, edge⟩, avoids⟩ := step
    have inside := Avoiding.contained prior closed initial
    exact (transfer.registers.unchanged slot (noWrite inside edge avoids .refl)).trans
      (ih fun earlierInside earlierEdge earlierAvoids remaining =>
        noWrite earlierInside earlierEdge earlierAvoids (remaining.tail ⟨⟨_, edge⟩, avoids⟩))

/-- **Slot stability over strong runs.** A relation between the original
value and its representative that holds when a strong run commits the
original's write holds at every later read that the write dominates. -/
theorem strong_relate_reads_after_write {program : Program} {f : ssa.SsaFunction}
    {base originalPc representativePc : Nat} {original representative : ssa.ValId}
    (code : ReferenceFunctionCode program f base)
    (accepted : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (originalSite : ReferenceWriteSite f base original originalPc)
    (representativeSite : ReferenceWriteSite f base representative representativePc)
    (isInstruction : originalPc ≠ base)
    (repEarlier : DominatesFrom (CfgSuccessor code.cfg) base representativePc originalPc)
    {runtime : Runtime World} {related : Option FullVal → Option FullVal → Prop}
    (agrees : ∀ {process args callers previous state writes},
      StrongRun code.cfg runtime program process args callers previous →
      StrongTransfer runtime program previous state writes →
      code.cfg.edge previous.frame.point.pc state.frame.point.pc writes →
      state.frame.point.pc = originalPc →
      related (state.frame.regs (CoreToFullSsa.slot code.entry.params.val original))
        (state.frame.regs (CoreToFullSsa.slot code.entry.params.val representative)))
    {process : Process World} {args : List FullVal} {callers : List Continuation} {state : State World}
    (run : StrongRun code.cfg runtime program process args callers state)
    (readAfter : DominatesFrom (CfgSuccessor code.cfg) base originalPc state.frame.point.pc) :
    related (state.frame.regs (CoreToFullSsa.slot code.entry.params.val original))
      (state.frame.regs (CoreToFullSsa.slot code.entry.params.val representative)) := by
  have required := readAfter.resolve_left isInstruction
  obtain ⟨previous, first, writes, priorRun, firstAt, transfer, edge, suffix⟩ :=
    (run.last_write_or_avoids originalPc).resolve_right required
  have firstRun := priorRun.take transfer edge
  have inFunction := firstRun.reference.functionRun.inFunction code.closed
  have originalKept := suffix.unchanged code.closed inFunction
    (fun inside edge avoids _ atSlot => avoids (code.write_only_at accepted fits originalSite inside edge atSlot))
  have representativeKept := suffix.unchanged code.closed inFunction
    (fun inside edge avoids afterRep atSlot => by
      have atRep := code.write_only_at accepted fits representativeSite inside edge atSlot
      by_cases same : representativePc = originalPc
      · exact avoids (atRep.trans same)
      have reachable : Relation.ReflTransGen (CfgSuccessor code.cfg) base originalPc := by
        rw [← firstAt]
        exact strong_function_pc_path firstRun.reference.functionRun
      exact operand_definition_requires_representative same reachable repEarlier readAfter
        (atRep ▸ afterRep))
  rw [originalKept, representativeKept]
  exact agrees priorRun transfer edge firstAt

end BeamcProofs.Opt.Extracted.MergeBlocksEntry
