import BeamcProofs.Opt.FullPassSound.Fold.CheckedActivation
import BeamcProofs.Opt.FullPassSound.Fold.CheckedEntryFacts
import BeamcProofs.Opt.FullPassSound.Fold.CheckedReturns

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc)
open FactsCheckProofs (BlockOK InstrOK)

variable {program : Program} {f : ssa.SsaFunction} {base : Nat}
  {code : ReferenceFunctionCode program f base} {runtime : Runtime World}

/-- One accepted table is checked with the exact computed definition
sites and a complete executable-row walk. -/
structure CheckedFactTable (core : ssa.SsaProgram) (facts : opt.facts.Facts)
    (fi : Usize) (f : ssa.SsaFunction) (table : alloc.vec.Vec witness.ValFact)
    (defs : alloc.vec.Vec opt.cfg.DefSite) where
  functionAt : core.functions.val[fi.val]? = some f
  tableAt : facts.vals.val[fi.val]? = some table
  definitions : opt.cfg.def_sites f = ok defs
  accepted : InterfProofs.bmem facts.accepted fi.val = true
  bits : opt.util.BitSet
  bitRow : facts.exec.val[fi.val]? = some bits
  seen : Nat → Prop
  walked : ExecutableRun f defs.deref table.deref seen []
  marks : ∀ b, seen b ↔ InterfProofs.bmem bits b = true
  tableFits : ∀ fact ∈ table.val, FactWellFormed fact
  blocks : ∀ {row : Nat} {block : ssa.SsaBlock}, f.blocks.val[row]? = some block →
    FactsCheckProofs.Exec facts fi.val row → BlockOK core fi.val block defs.deref facts

/-- A successful per-function replay also supplies the semantic certificate. -/
def CheckedFactTable.of_check_function
    {core : ssa.SsaProgram} {fi : Usize} {facts : opt.facts.Facts}
    {table : alloc.vec.Vec witness.ValFact} {defs : alloc.vec.Vec opt.cfg.DefSite}
    (functionAt : core.functions.val[fi.val]? = some f)
    (tableAt : facts.vals.val[fi.val]? = some table)
    (definitions : opt.cfg.def_sites f = ok defs)
    (accepted : InterfProofs.bmem facts.accepted fi.val = true)
    (bits : opt.util.BitSet) (bitRow : facts.exec.val[fi.val]? = some bits)
    (seen : Nat → Prop) (walked : ExecutableRun f defs.deref table.deref seen [])
    (marks : ∀ b, seen b ↔ InterfProofs.bmem bits b = true)
    (tableFits : ∀ fact ∈ table.val, FactWellFormed fact)
    {before after : opt.facts.Marks}
    (checked : opt.facts.check_function core fi defs.deref facts before = ok (false, after)) :
    CheckedFactTable core facts fi f table defs where
  functionAt := functionAt
  tableAt := tableAt
  definitions := definitions
  accepted := accepted
  bits := bits
  bitRow := bitRow
  seen := seen
  walked := walked
  marks := marks
  tableFits := tableFits
  blocks := by
    intro row block atRow exec
    obtain ⟨actual, atFunction, covers⟩ :=
      FactsCheckProofs.check_function_sound _ _ _ _ _ _ checked accepted
    cases Option.some.inj (atFunction.symm.trans functionAt)
    have atIndex := List.getElem?_eq_some_iff.mp atRow
    exact atIndex.2 ▸ covers row atIndex.1 exec

theorem CheckedFactTable.block
    {core : ssa.SsaProgram} {fi : Usize} {facts : opt.facts.Facts}
    {table : alloc.vec.Vec witness.ValFact} {defs : alloc.vec.Vec opt.cfg.DefSite}
    (checked : CheckedFactTable core facts fi f table defs) {row : Nat} {block : ssa.SsaBlock}
    (atRow : f.blocks.val[row]? = some block) (seen : checked.seen row) :
    BlockOK core fi.val block defs.deref facts :=
  checked.blocks atRow ⟨checked.bits, checked.bitRow, (checked.marks row).mp seen⟩

/-- Build the checked activation state over the exact reference history.
The entry arguments and the ordinary instruction commits carry the only
value obligations. Branch and side-exit propagation use the checker itself. -/
theorem checked_activation_history
    {core : ssa.SsaProgram} {fi : Usize} {facts : opt.facts.Facts}
    {table : alloc.vec.Vec witness.ValFact} {defs : alloc.vec.Vec opt.cfg.DefSite}
    (checked : CheckedFactTable core facts fi f table defs)
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (rows : f.blocks.val.length ≤ 2 ^ 32)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    {process : Process World} {args : List FullVal} {callers : List Continuation} {state : State World}
    (entry : ScopedFacts code table.deref base
      (State.initial ⟨f.mod_atom.val, base⟩ process args).frame.regs)
    (commits : ∀ {before after : State World} {writes : List Nat}
      (active : CheckedActivation code table.deref defs.deref before),
      ReachableReferenceRun code.cfg runtime program process args callers before →
      ProgramReachable runtime program before →
      ProgramReachable runtime program after →
      ReferenceTransfer runtime program before after writes →
      ReferenceBuiltinTransition runtime program before after →
      code.cfg.edge before.frame.point.pc after.frame.point.pc writes →
      ∀ {opcode : ssa.SsaInstr},
        active.point.block.instrs.val[active.point.column]? = some opcode →
        InstrOK core fi.val opcode facts →
        after.frame.point.pc = active.point.pc base + 1 →
        ScopedFacts code table.deref after.frame.point.pc after.frame.regs)
    (reached : ProgramReachable runtime program state)
    (history : ReachableReferenceRun code.cfg runtime program process args callers state) :
    Nonempty (CheckedActivation code table.deref defs.deref state) := by
  induction history with
  | entry => exact CheckedActivation.entry entry callers
  | take prior beforeReached transfer observed edge ih =>
    obtain ⟨active⟩ := ih beforeReached
    exact active.move verified rows fits edgesFit checked.definitions checked.functionAt checked.tableAt
      checked.accepted checked.walked checked.block prior.run edge transfer
      (fun {_} atOpcode accepted adjacent {_ _} scope read =>
        commits active prior beforeReached reached transfer observed edge atOpcode accepted adjacent scope read)

/-- A checked activation gives the exact value relation consumed by
constant folding and the original-slot Peephole facts. -/
theorem checked_activation_value_facts
    {facts : opt.facts.Facts} {fi : Usize} {table : alloc.vec.Vec witness.ValFact}
    {defs : alloc.vec.Vec opt.cfg.DefSite} (tableAt : facts.vals.val[fi.val]? = some table)
    (sound : ∀ {state : State World} {process : Process World} {args : List FullVal}
      {callers : List Continuation}, ProgramReachable runtime program state →
      ReachableReferenceRun code.cfg runtime program process args callers state →
      Nonempty (CheckedActivation code table.deref defs.deref state)) :
    ValueFacts (ReferenceSlotValues code runtime fi) facts.vals := by
  intro fn index row fact value stored found observed
  obtain ⟨rfl, id, initial, args, callers, state, rfl, reached, history, scope, read⟩ := observed
  cases Option.some.inj (stored.symm.trans tableAt)
  obtain ⟨active⟩ := sound reached history
  have checked := active.known scope read
  rw [FactsCheckProofs.deref_val, FactsCheckProofs.getP, List.getD_eq_getElem?_getD,
    found, Option.getD_some] at checked
  exact checked

/-- The scoped checker invariant also identifies the precise row the
production executable bitmap must mark at an observed program counter. -/
theorem CheckedFactTable.active_row
    {core : ssa.SsaProgram} {fi : Usize} {facts : opt.facts.Facts} {defs : alloc.vec.Vec opt.cfg.DefSite}
    {table : alloc.vec.Vec witness.ValFact} (checked : CheckedFactTable core facts fi f table defs)
    {state : State World} (active : CheckedActivation code table.deref defs.deref state) :
    FactsCheckProofs.Exec facts fi.val active.point.row.val := by
  have root : f.blocks.val[0]? = some code.entry := by
    simpa only [List.head?_eq_getElem?] using code.entryRead
  have seen := checked.walked.covers (List.getElem?_eq_some_iff.mp root).1 active.executable
  exact ⟨checked.bits, checked.bitRow, (checked.marks _).mp seen⟩

end BeamcProofs.Opt.FullPassSound.Fold
