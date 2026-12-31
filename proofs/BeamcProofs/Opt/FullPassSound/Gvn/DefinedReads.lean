import BeamcProofs.Opt.Preserve.Facts
import BeamcProofs.Opt.FullPassSound.Gvn.ScopedExecution
import BeamcProofs.Opt.FullPassSound.Gvn.Coordinates
import BeamcProofs.Opt.FullPassSound.Gvn.ReachableHistory
/-
  A value in scope is defined in the registers.

  In an activation of a verified function, every edge that arrives at the
  write site of a value writes its register. The register then keeps its
  value on every path that avoids the site, so a read dominated by the site
  finds a value. Entry parameters are the exception: the activation itself
  supplies them, so their registers are defined whenever it is entered with
  at least as many arguments as the entry block has parameters.
-/

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Extracted.CoreToFullSsa (blockPc operand slot)

section Positions

variable (f : ssa.SsaFunction) (base : Nat)

theorem blockPc_step {row : Nat} (inside : row < f.blocks.val.length) :
    blockPc f base (row + 1) = blockPc f base row + (f.blocks.val[row]'inside).instrs.val.length + 1 := by
  unfold blockPc
  rw [List.take_succ, List.getElem?_eq_getElem inside, List.foldl_append]
  rfl

theorem blockPc_gap' {row row' : Nat} (order : row < row') (within : row' ≤ f.blocks.val.length) :
    blockPc f base row + (f.blocks.val[row]'(by omega)).instrs.val.length + 1 ≤ blockPc f base row' := by
  rw [← blockPc_step f base (by omega)]
  exact Extracted.CoreToFullSsa.blockPc_mono_for_replacement f base _ _ order within

/-- A PC names at most one row and one position in it. -/
theorem position_eq {row row' index index' : Nat}
    (inside : row < f.blocks.val.length) (inside' : row' < f.blocks.val.length)
    (within : index ≤ (f.blocks.val[row]'inside).instrs.val.length)
    (within' : index' ≤ (f.blocks.val[row']'inside').instrs.val.length)
    (same : blockPc f base row + index = blockPc f base row' + index') : row = row' ∧ index = index' := by
  rcases Nat.lt_trichotomy row row' with smaller | equal | larger
  · have gap := blockPc_gap' f base smaller (Nat.le_of_lt inside')
    omega
  · subst equal
    exact ⟨rfl, by omega⟩
  · have gap := blockPc_gap' f base larger (Nat.le_of_lt inside)
    omega

end Positions

theorem definition_site_width {block : ssa.SsaBlock} {offset : Nat} {destinations : List ssa.ValId}
    (found : (block.params.val :: block.instrs.val.map verifierDestinations)[offset]? = some destinations) :
    offset ≤ block.instrs.val.length := by
  have := (List.getElem?_eq_some_iff.mp found).1
  simp at this
  omega

/-- Every reference edge that arrives at the write site of a value writes
its register. -/
theorem ReferenceFunctionCode.site_written {program : Program} {f : ssa.SsaFunction} {base pc next : Nat}
    {writes : List Nat} (code : ReferenceFunctionCode program f base) (inside : code.cfg.contains pc)
    (edge : code.cfg.edge pc next writes) {value : ssa.ValId} (site : ReferenceWriteSite f base value next) :
    slot code.entry.params.val value ∈ writes := by
  obtain ⟨row, offset, block, destinations, atRow, atOffset, member, nextAt⟩ := site
  change (block.params.val :: block.instrs.val.map verifierDestinations)[offset]? = some destinations
    at atOffset
  have offsetWithin := definition_site_width atOffset
  obtain ⟨rowInside, rowSame⟩ := List.getElem?_eq_some_iff.mp atRow
  obtain ⟨actual, read, located⟩ := code.instruction_location inside
  have takes : (next, writes) ∈ referenceSuccessors pc actual := by
    change (next, writes) ∈ (match (program.blocks f.mod_atom.val)[pc]? with
      | none => []
      | some (.prim body) => primitiveSuccessors pc [] body
      | some (.control term) => controlSuccessors pc [] term
      | some (.ext body) => extSuccessors pc [] body) at edge
    rw [read] at edge
    cases actual <;> exact edge
  -- The arrival is a row entry, whose parameters it writes.
  have atEntry (target : Nat) (targetBlock : ssa.SsaBlock) (targetAt : f.blocks.val[target]? = some targetBlock)
      (landed : next = blockPc f base target) : offset = 0 ∧ block = targetBlock := by
    obtain ⟨targetInside, targetSame⟩ := List.getElem?_eq_some_iff.mp targetAt
    have same := position_eq f base (index := offset) (index' := 0) rowInside targetInside
      (by rw [rowSame]; exact offsetWithin) (Nat.zero_le _) (by rw [← nextAt, landed, Nat.add_zero])
    obtain ⟨rfl, zero⟩ := same
    exact ⟨zero, Option.some.inj (atRow.symm.trans targetAt)⟩
  cases located with
  | instruction row' column block' instruction actual rowAt' columnAt' position lowered =>
    rcases lowered_instruction_transfer lowered takes with ⟨advance, committed⟩ |
        ⟨target, _, targetInside, landed, nothing, empty⟩
    · obtain ⟨inside', same'⟩ := List.getElem?_eq_some_iff.mp rowAt'
      have columnInside := (List.getElem?_eq_some_iff.mp columnAt').1
      have same := position_eq f base (index := offset) (index' := column + 1) rowInside inside'
        (by rw [rowSame]; exact offsetWithin) (by rw [same']; omega)
        (by rw [← nextAt, advance, position, Nat.add_assoc])
      obtain ⟨rfl, rfl⟩ := same
      cases Option.some.inj (atRow.symm.trans rowAt')
      simp only [List.getElem?_cons_succ, List.getElem?_map, columnAt', Option.map_some,
        Option.some.injEq] at atOffset
      subst atOffset
      rw [committed]
      exact List.mem_map_of_mem member
    · obtain ⟨targetBlock, targetAt⟩ : ∃ targetBlock, f.blocks.val[target.val]? = some targetBlock :=
        ⟨_, List.getElem?_eq_getElem targetInside⟩
      obtain ⟨zero, rfl⟩ := atEntry target.val targetBlock targetAt landed
      subst zero
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atOffset
      subst atOffset
      rw [empty _ targetAt] at member
      cases member
  | terminator row' block' term rowAt' position lowered =>
    obtain ⟨target, _, targetBlock, targetAt, landed, committed⟩ := lowered_terminator_transfer lowered takes
    obtain ⟨zero, rfl⟩ := atEntry target.val targetBlock targetAt landed
    subst zero
    simp only [List.getElem?_cons_zero, Option.some.injEq] at atOffset
    subst atOffset
    rw [committed]
    exact List.mem_map_of_mem member

section Runs

variable {program : Program} {f : ssa.SsaFunction} {base : Nat} {runtime : Runtime World}
  {process : Process World} {args : List FullVal} {callers : List Continuation}

/-- An arrival at a write site other than the activation entry defines the
value's register. -/
theorem ReferenceFunctionCode.defined_at_site (code : ReferenceFunctionCode program f base)
    {state : State World} (run : ReferenceRun code.cfg runtime program process args callers state)
    {value : ssa.ValId} (site : ReferenceWriteSite f base value state.frame.point.pc)
    (away : state.frame.point.pc ≠ base) :
    (state.frame.regs (slot code.entry.params.val value)).isSome := by
  cases run with
  | entry => exact (away rfl).elim
  | take earlier transfer edge =>
    have inside := earlier.functionRun.inFunction code.closed
    obtain ⟨found, read⟩ := transfer.registers.registers.defined _ (code.site_written inside edge site)
    simp [read]

/-- Every register below the entry arity stays defined in an activation that
received at least that many arguments. -/
theorem ReferenceRun.entry_defined {cfg : FunctionCfg} {state : State World}
    (run : ReferenceRun cfg runtime program process args callers state) {index : Nat}
    (filled : index < args.length) : (state.frame.regs index).isSome := by
  induction run with
  | entry => simp [State.initial, List.getElem?_eq_getElem filled]
  | @take before after writes _ transfer _ ih =>
    by_cases written : index ∈ writes
    · obtain ⟨found, read⟩ := transfer.registers.registers.defined _ written
      simp [read]
    · rw [transfer.registers.registers.unchanged _ written]
      exact ih

/-- **A value in scope is defined.** In an activation of a verified function
that received at least the entry arguments, every value in scope at the
current PC reads a value. -/
theorem ReferenceFunctionCode.scope_defined (code : ReferenceFunctionCode program f base)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32)
    {state : State World} (run : ReferenceRun code.cfg runtime program process args callers state)
    (filled : code.entry.params.val.length ≤ args.length)
    {value : ssa.ValId} (scope : ReferenceValueInScope code value state.frame.point.pc) :
    (state.frame.regs (slot code.entry.params.val value)).isSome := by
  obtain ⟨writer, site, dominates⟩ := scope
  by_cases entry : writer = base
  · -- The site at the entry is the entry block's parameter list.
    rw [entry] at site
    obtain ⟨row, offset, block, destinations, atRow, atOffset, member, at_⟩ := site
    change (block.params.val :: block.instrs.val.map verifierDestinations)[offset]? = some destinations
      at atOffset
    obtain ⟨rowInside, rowSame⟩ := List.getElem?_eq_some_iff.mp atRow
    have zero : row = 0 ∧ offset = 0 := by
      rcases Nat.eq_zero_or_pos row with rfl | positive
      · exact ⟨rfl, by simp [blockPc] at at_; omega⟩
      · have below := Extracted.CoreToFullSsa.blockPc_pos (f := f) (base := base) positive (Nat.le_of_lt rowInside)
        omega
    obtain ⟨rfl, rfl⟩ := zero
    simp only [List.getElem?_cons_zero, Option.some.injEq] at atOffset
    subst atOffset
    have entryBlock := code.entryRead
    rw [List.head?_eq_getElem?, atRow] at entryBlock
    cases Option.some.inj entryBlock
    have index : slot code.entry.params.val value < code.entry.params.val.length := by
      unfold slot
      cases found : code.entry.params.val.idxOf? value with
      | none => exact absurd member (List.idxOf?_eq_none_iff.mp found)
      | some i => exact (List.idxOf?_eq_some_iff.mp found).1
    exact run.entry_defined (Nat.lt_of_lt_of_le index filled)
  · have refl : DominatesFrom (CfgSuccessor code.cfg) base writer writer := by
      refine .inr fun path => ?_
      cases path with
      | refl => exact entry rfl
      | tail _ step => exact step.2 rfl
    exact code.relate_reads_after_write (related := fun left _ => left.isSome = true) accepted fits
      site site entry refl (fun earlier located => code.defined_at_site earlier (located ▸ site)
        (by rw [located]; exact entry)) run dominates

/-- Every reachable entry of a function at this point receives at least
`arity` arguments. -/
def EntryArgumentsFilled (program : Program) (moduleAtom base arity : Nat) : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (process : Process World) (args : List FullVal)
    (callers : List Continuation),
    ProgramReachable runtime program { State.initial ⟨moduleAtom, base⟩ process args with stack := callers } →
    arity ≤ args.length

theorem ReachableReferenceRun.entry_reachable {cfg : FunctionCfg} {state : State World}
    (history : ReachableReferenceRun cfg runtime program process args callers state)
    (reachable : ProgramReachable runtime program state) :
    ProgramReachable runtime program { State.initial ⟨cfg.modAtom, cfg.entry⟩ process args with stack := callers } := by
  induction history with
  | entry => exact reachable
  | take _ before _ _ _ ih => exact ih before

theorem ReachableReferenceRun.filled {cfg : FunctionCfg} {state : State World}
    (history : ReachableReferenceRun cfg runtime program process args callers state)
    (reachable : ProgramReachable runtime program state) {arity : Nat}
    (entries : EntryArgumentsFilled program cfg.modAtom cfg.entry arity) : arity ≤ args.length :=
  entries runtime process args callers (history.entry_reachable reachable)

/-- Every reachable entry of `f`, wherever it is placed, receives at least
its entry arguments. -/
def FunctionEntryReadable (input : ssa.SsaProgram) (program : Program) (f : ssa.SsaFunction) : Prop :=
  ∀ base, (f, base) ∈ Extracted.CoreToFullSsa.Internal.moduleLayout input f.mod_atom.val →
    EntryArgumentsFilled program f.mod_atom.val base ((f.blocks.val.head?.map (·.params.val.length)).getD 0)

theorem ReferenceFunctionCode.entry_arity (code : ReferenceFunctionCode program f base) :
    code.entry.params.val.length = (f.blocks.val.head?.map (·.params.val.length)).getD 0 := by
  simp [code.entryRead]

theorem edge_arguments_operands {d : ssa.BlockId} {args : List ssa.ValId} {entry : List ssa.ValId} {e : Edge}
    (lowered : Extracted.CoreToFullSsa.edge f base entry d args = some e) :
    ∀ pair ∈ e.arguments, ∃ value, pair.2 = operand entry value := by
  intro pair member
  unfold Extracted.CoreToFullSsa.edge at lowered
  cases atD : f.blocks.val[d.val]? with
  | none => simp [atD] at lowered
  | some blk =>
    simp only [atD, Option.bind_eq_bind, Option.bind_some] at lowered
    split at lowered
    · cases Option.some.inj lowered
      obtain ⟨⟨_, value⟩, _, rfl⟩ := List.mem_map.mp member
      exact ⟨value, rfl⟩
    · cases lowered

/-- **Edge arguments are defined.** At a lowered conditional terminator of a
verified function, in an activation that received its entry arguments,
every argument of each lowered edge reads a value. -/
theorem ReferenceFunctionCode.edge_argument_defined (code : ReferenceFunctionCode program f base)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    {row : Nat} {block : ssa.SsaBlock} (rowAt : f.blocks.val[row]? = some block) {condition : Operand}
    {yes no : Edge}
    (lowered : Extracted.CoreToFullSsa.term f base code.entry.params.val code.resolve block.term code.link =
      some (.condBr condition yes no))
    {state : State World} (run : ReferenceRun code.cfg runtime program process args callers state)
    (filled : code.entry.params.val.length ≤ args.length)
    (located : state.frame.point.pc = blockPc f base row + block.instrs.val.length)
    {e : Edge} (which : e = yes ∨ e = no)
    (edgeLowered : ∃ d targetArgs, Extracted.CoreToFullSsa.edge f base code.entry.params.val d targetArgs = some e)
    {pair : Nat × Operand} (member : pair ∈ e.arguments) :
    ∃ value, pair.2.read state.frame.regs = some value := by
  obtain ⟨d, targetArgs, edgeAt⟩ := edgeLowered
  obtain ⟨x, same⟩ := edge_arguments_operands edgeAt pair member
  have operandAt : pair.2 ∈ controlOperands (.condBr condition yes no) := by
    refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨e, ?_, List.mem_map.mpr ⟨pair, member, rfl⟩⟩)
    rcases which with rfl | rfl <;> simp
  rw [same] at operandAt ⊢
  have scope := code.terminator_reads_scope accepted fits edgesFit rowAt lowered operandAt
  rw [← located] at scope
  obtain ⟨value, read⟩ :=
    Option.isSome_iff_exists.mp (code.scope_defined accepted fits run filled scope)
  exact ⟨value, by simpa [operand, Operand.read] using read⟩

end Runs

end BeamcProofs.Opt.FullPassSound.Gvn
