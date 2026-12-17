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

/-- A movable box reads a raw integer or float literal. The verifier
supplies dominance when the literal and box are in different blocks. -/
inductive LiteralBoxSite (f : ssa.SsaFunction) : ssa.SsaInstr → ssa.ValId → Prop where
  | integer {dst src : ssa.ValId} {r k : Nat} {block : ssa.SsaBlock} {n : I64}
      (typed : f.val_types.val[src.val]? = some .I64)
      (row : f.blocks.val[r]? = some block)
      (literal : block.instrs.val[k]? = some (.ConstSmall src n)) :
      LiteralBoxSite f (.BoxI64 dst src) dst
  | float {dsts args : alloc.vec.Vec ssa.ValId} {dst src : ssa.ValId}
      {r k : Nat} {block : ssa.SsaBlock} {bits : U64}
      (destination : dsts.val = [dst]) (operand : args.val = [src])
      (typed : f.val_types.val[src.val]? = some .F64)
      (row : f.blocks.val[r]? = some block)
      (literal : block.instrs.val[k]? = some (.ConstFloatBits src bits)) :
      LiteralBoxSite f (.Prim dsts .FloatBox args none) dst

def RawLiteralBoxInputs (f : ssa.SsaFunction) : Prop :=
  ∀ {row column : Nat} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr} {dst : ssa.ValId},
    f.blocks.val[row]? = some block → block.instrs.val[column]? = some instruction →
    Movable instruction dst → LiteralBoxSite f instruction dst

theorem LiteralBoxInputs.raw {f : ssa.SsaFunction} (fragment : LiteralBoxInputs f) :
    RawLiteralBoxInputs f := by
  intro _ _ _ _ _ atRow atInstr mobile
  obtain ⟨_, _, _, _, _, rfl, typed, row, literal⟩ := fragment atRow atInstr mobile
  exact .integer typed row literal

private theorem lower_raw_integer {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {src : ssa.ValId} {n : I64}
    (typed : f.val_types.val[src.val]? = some .I64) :
    CoreToFullSsa.instr f base entry (.ConstSmall src n) link =
      some (.prim ⟨.move, [.constant (.i64 (Int64.ofInt n.val))], [slot entry src], none⟩) := by
  simp [CoreToFullSsa.instr, CoreToFullSsa.Internal.smallValue, CoreToFullSsa.Internal.valueType, typed]
  rfl

private theorem lower_raw_float {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {src : ssa.ValId} {bits : U64}
    (typed : f.val_types.val[src.val]? = some .F64) :
    CoreToFullSsa.instr f base entry (.ConstFloatBits src bits) link =
      some (.prim ⟨.move, [.constant (.f64 (UInt64.ofNat bits.val))], [slot entry src], none⟩) := by
  simp [CoreToFullSsa.instr, CoreToFullSsa.Internal.valueType]
  rw [typed]
  rfl

private theorem scoped_raw_literal
    {f : ssa.SsaFunction} {source : Program} {base : Nat}
    (code : ReferenceFunctionCode source f base) {runtime : Runtime World}
    {s : State World} {process : Process World} {args : List FullVal} {callers : List Continuation}
    (reached : ProgramReachable runtime source s)
    (history : ReachableReferenceRun code.cfg runtime source process args callers s)
    {id : ssa.ValId} {instruction : ssa.SsaInstr} {raw : FullVal}
    {row column : Nat} {block : ssa.SsaBlock}
    (atRow : f.blocks.val[row]? = some block) (atInstr : block.instrs.val[column]? = some instruction)
    (defines : id ∈ verifierDestinations instruction)
    (lowered : CoreToFullSsa.instr f base code.entry.params.val instruction code.link =
      some (.prim ⟨.move, [.constant raw], [slot code.entry.params.val id], none⟩))
    (verified : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (scope : ReferenceValueInScope code id s.frame.point.pc) :
    (operand code.entry.params.val id).read s.frame.regs = some raw := by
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

theorem RawLiteralBoxInputs.readable
    {p : ssa.SsaProgram} {fi : Usize} {f : ssa.SsaFunction} {source : Program} {external : Exports}
    (fragment : RawLiteralBoxInputs f) (selected : p.functions.val[fi.val]? = some f)
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (entries : ReferenceExternalEntries p external)
    (verified : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (runtime : Runtime World) :
    BoxReadable runtime source f (historyBase selected) (entryParams f) (CoreToFullSsa.programLink (funIndex := none) p) := by
  let base := historyBase selected
  obtain ⟨code, resolve, link⟩ :=
    linked_reference_function_at before (List.mem_of_getElem? selected)
      (historyReplacement selected).selected_locations.1
  rw [← code_entry_params code, ← link]
  intro s reached row block column instruction dst op atRow atInstr movable atPc compiled
  have moduleAt : s.currentModule = f.mod_atom.val := congrArg Point.modAtom atPc
  have pcAt : s.frame.point.pc = blockPc f base row + column := congrArg Point.pc atPc
  have within := position_range f base atRow (List.getElem?_eq_some_iff.mp atInstr).1.le
  have inside : base ≤ s.frame.point.pc ∧ s.frame.point.pc < blockPc f base f.blocks.val.length := by
    rw [pcAt]
    exact within
  obtain ⟨process, args, history⟩ :=
    reachable_reference_history selected before entries code link resolve rfl reached moduleAt inside
  cases fragment atRow atInstr movable with
  | @integer dst src r k definition n typed rowAt literalAt =>
    have lowerBox : CoreToFullSsa.instr f base code.entry.params.val (.BoxI64 dst src) code.link =
        some (.prim ⟨.boxI64, [operand code.entry.params.val src], [slot code.entry.params.val dst], none⟩) := rfl
    rw [lowerBox] at compiled
    cases Option.some.inj compiled
    have scope := code.instruction_reads_scope verified fits edgesFit atRow atInstr lowerBox
      (id := src) (by simp [blockOperands])
    have observed := scoped_raw_literal code reached history rowAt literalAt
      (by simp [verifierDestinations]) (lower_raw_integer typed) verified fits (pcAt.symm ▸ scope)
    exact ⟨[.i64 (Int64.ofInt n.val)], _, by simp [movedOperands, observed], SinkSimulation.ReadValue.integer _⟩
  | @float dsts args dst src r k definition bits destination argument typed rowAt literalAt =>
    have lowerBox : CoreToFullSsa.instr f base code.entry.params.val
        (.Prim dsts .FloatBox args none) code.link =
        some (.prim ⟨.floatBox, [operand code.entry.params.val src], [slot code.entry.params.val dst], none⟩) := by
      simp [CoreToFullSsa.instr, CoreToFullSsa.prim, CoreToFullSsa.Internal.continuation, destination, argument]
    rw [lowerBox] at compiled
    simp only [movedOperands, argument, List.map_cons, List.map_nil] at compiled
    cases Option.some.inj compiled
    have scope := code.instruction_reads_scope verified fits edgesFit atRow atInstr lowerBox
      (id := src) (by simp [blockOperands])
    have observed := scoped_raw_literal code reached history rowAt literalAt
      (by simp [verifierDestinations]) (lower_raw_float typed) verified fits (pcAt.symm ▸ scope)
    exact ⟨[.f64 (UInt64.ofNat bits.val)], _, by simp [movedOperands, argument, observed],
      SinkSimulation.ReadValue.float _⟩

theorem LiteralBoxInputs.readable
    {p : ssa.SsaProgram} {fi : Usize} {f : ssa.SsaFunction} {source : Program} {external : Exports}
    (fragment : LiteralBoxInputs f) (selected : p.functions.val[fi.val]? = some f)
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (entries : ReferenceExternalEntries p external)
    (verified : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (runtime : Runtime World) :
    BoxReadable runtime source f (historyBase selected) (entryParams f) (CoreToFullSsa.programLink (funIndex := none) p) :=
  RawLiteralBoxInputs.readable fragment.raw selected before entries verified fits edgesFit runtime

end BeamcProofs.Opt.Extracted.SinkLayout

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn

/-- The actual production sink run is a checked stage when each movable
integer or float box reads a raw literal at its verified dominating definition. -/
theorem ProductionOptStage.ofSinkRawLiteralInputs {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {f output : ssa.SsaFunction} {moves : U32}
    {external : Exports} {source target : Program}
    (run : opt.sink.sink_boxes f = ok (moves, output))
    (selected : p.functions.val[fi.val]? = some f)
    (replace : q = {p with functions := p.functions.set fi output})
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) q external = some target)
    (entries : ReferenceExternalEntries p external)
    (verified : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (fragment : SinkLayout.RawLiteralBoxInputs f) : ProductionOptStage contract source target :=
  .ofSinkVerified run selected replace before after entries verified fits edgesFit
    (fun runtime _ => fragment.readable selected before entries verified fits edgesFit runtime)

/-- The actual production sink run is a checked stage when each movable
box reads a raw literal at its verified dominating definition. -/
theorem ProductionOptStage.ofSinkLiteralInputs {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {f output : ssa.SsaFunction} {moves : U32}
    {external : Exports} {source target : Program}
    (run : opt.sink.sink_boxes f = ok (moves, output))
    (selected : p.functions.val[fi.val]? = some f)
    (replace : q = {p with functions := p.functions.set fi output})
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) q external = some target)
    (entries : ReferenceExternalEntries p external)
    (verified : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (fragment : SinkLayout.LiteralBoxInputs f) : ProductionOptStage contract source target :=
  .ofSinkRawLiteralInputs run selected replace before after entries verified fits edgesFit fragment.raw

end BeamcProofs.Opt.FullPassSound
