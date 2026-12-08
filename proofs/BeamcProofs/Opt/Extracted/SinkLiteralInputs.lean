import BeamcProofs.Opt.Extracted.SinkStage
import BeamcProofs.Opt.FullPassSound.Fold.ReferenceTransfers

namespace BeamcProofs.Opt.Extracted.SinkLayout

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound FullPassSound.Gvn FullPassSound.Fold
open CoreToFullSsa (operand slot blockPc)
open Compaction (blockOperands)

set_option Elab.async false
set_option maxHeartbeats 3000000

/-- In the checked fragment, each movable instruction is an integer box
whose operand has a raw integer literal definition. The verifier supplies
scope and uniqueness, so the definition can be in another block. -/
def LiteralBoxInputs (f : ssa.SsaFunction) : Prop :=
  ∀ {row column : Nat} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr} {dst : ssa.ValId},
    f.blocks.val[row]? = some block → block.instrs.val[column]? = some instruction → Movable instruction dst →
    ∃ (src : ssa.ValId) (r k : Nat) (definition : ssa.SsaBlock) (n : I64),
      instruction = .BoxI64 dst src ∧ f.val_types.val[src.val]? = some .I64 ∧
      f.blocks.val[r]? = some definition ∧ definition.instrs.val[k]? = some (.ConstSmall src n)

private theorem lower_raw_integer {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {src : ssa.ValId} {n : I64}
    (typed : f.val_types.val[src.val]? = some .I64) :
    CoreToFullSsa.instr f base entry (.ConstSmall src n) link =
      some (.prim ⟨.move, [.constant (.i64 (Int64.ofInt n.val))], [slot entry src], none⟩) := by
  simp [CoreToFullSsa.instr, CoreToFullSsa.Internal.smallValue, CoreToFullSsa.Internal.valueType, typed]
  rfl

private theorem scoped_raw_literal
    {f : ssa.SsaFunction} {source : Program} {base : Nat}
    (code : ReferenceFunctionCode source f base) {runtime : Runtime World}
    {s : State World} {process : Process World} {args : List FullVal} {callers : List Continuation}
    (reached : ProgramReachable runtime source s)
    (history : ReachableReferenceRun code.cfg runtime source process args callers s)
    {id : ssa.ValId} {n : I64} {row column : Nat} {block : ssa.SsaBlock}
    (atRow : f.blocks.val[row]? = some block) (atInstr : block.instrs.val[column]? = some (.ConstSmall id n))
    (typed : f.val_types.val[id.val]? = some .I64)
    (verified : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (scope : ReferenceValueInScope code id s.frame.point.pc) :
    (operand code.entry.params.val id).read s.frame.regs = some (.i64 (Int64.ofInt n.val)) := by
  have lowered := lower_raw_integer (base := base) (entry := code.entry.params.val) (link := code.link)
    (n := n) typed
  have defines : id ∈ verifierDestinations (.ConstSmall id n) := by simp [verifierDestinations]
  obtain ⟨writer, site, dominates⟩ := scope
  have atWriter := site.unique (verified_unique_destinations verified fits)
    (ReferenceWriteSite.instruction (base := base) atRow atInstr defines)
  subst writer
  have afterEntry := instruction_continuation_after_base (base := base) (index := column)
    (List.getElem?_eq_some_iff.mp atRow).1
  obtain ⟨value, read, _⟩ := reference_dominating_read (slot := slot code.entry.params.val id)
    (valid := fun _ => True) history dominates
    (by
      intro impossible
      change _ = base at impossible
      exact (Nat.ne_of_gt afterEntry impossible).elim)
    (by
      intro earlier later writes prior _ edge arrived
      exact primitive_continuation_commits code atRow atInstr lowered (by simp)
        (prior.run.functionRun.inFunction code.closed) (arrived ▸ edge))
    (by intros; trivial)
  have observed : ReferenceSlotValues code runtime 0#usize 0 id.val value :=
    ⟨rfl, id, process, args, callers, s, rfl, reached, history, ⟨_, site, dominates⟩, read⟩
  have valueEq := reference_constant_write verified fits atRow atInstr defines lowered observed
  rw [valueEq] at read
  exact read

theorem LiteralBoxInputs.readable
    {p : ssa.SsaProgram} {fi : Usize} {f : ssa.SsaFunction} {source : Program} {external : Exports}
    (fragment : LiteralBoxInputs f) (selected : p.functions.val[fi.val]? = some f)
    (before : CoreToFullSsa.program p external = some source)
    (entries : ReferenceExternalEntries p external)
    (verified : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (runtime : Runtime World) :
    BoxReadable runtime source f (historyBase selected) (entryParams f) (CoreToFullSsa.programLink p) := by
  let base := historyBase selected
  obtain ⟨code, resolve, link⟩ :=
    linked_reference_function_at before (List.mem_of_getElem? selected)
      (historyReplacement selected).selected_locations.1
  rw [← code_entry_params code, ← link]
  intro s reached row block column instruction dst op atRow atInstr movable atPc compiled
  obtain ⟨src, r, k, definition, n, rfl, typed, rowAt, literalAt⟩ := fragment atRow atInstr movable
  have lowerBox : CoreToFullSsa.instr f base code.entry.params.val (.BoxI64 dst src) code.link =
      some (.prim ⟨.boxI64, [operand code.entry.params.val src], [slot code.entry.params.val dst], none⟩) := rfl
  rw [lowerBox] at compiled
  cases Option.some.inj compiled
  have moduleAt : s.currentModule = f.mod_atom.val := congrArg Point.modAtom atPc
  have pcAt : s.frame.point.pc = blockPc f base row + column := congrArg Point.pc atPc
  have within := position_range f base atRow (List.getElem?_eq_some_iff.mp atInstr).1.le
  have inside : base ≤ s.frame.point.pc ∧ s.frame.point.pc < blockPc f base f.blocks.val.length := by
    rw [pcAt]
    exact within
  obtain ⟨process, args, history⟩ :=
    reachable_reference_history selected before entries code link resolve rfl reached moduleAt inside
  have scope := code.instruction_reads_scope verified fits edgesFit atRow atInstr lowerBox
    (id := src) (by simp [blockOperands])
  have observed := scoped_raw_literal code reached history rowAt literalAt typed verified fits (pcAt.symm ▸ scope)
  exact ⟨[.i64 (Int64.ofInt n.val)], _, by simp [movedOperands, observed],
    SinkSimulation.ReadValue.integer _⟩

end BeamcProofs.Opt.Extracted.SinkLayout

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn

/-- The actual production sink run is a checked stage when each movable
box reads a raw literal at its verified dominating definition. -/
theorem ProductionOptStage.ofSinkLiteralInputs {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {f output : ssa.SsaFunction} {moves : U32}
    {external : Exports} {source target : Program}
    (run : opt.sink.sink_boxes f = ok (moves, output))
    (selected : p.functions.val[fi.val]? = some f)
    (replace : q = {p with functions := p.functions.set fi output})
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program q external = some target)
    (entries : ReferenceExternalEntries p external)
    (verified : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (fragment : SinkLayout.LiteralBoxInputs f) : ProductionOptStage contract source target :=
  .ofSinkVerified run selected replace before after entries verified fits edgesFit
    (fun runtime _ => fragment.readable selected before entries verified fits edgesFit runtime)

end BeamcProofs.Opt.FullPassSound
