import BeamcProofs.Opt.Extracted.SinkLowering
import BeamcProofs.Opt.Extracted.SinkLockCode
import BeamcProofs.Opt.Extracted.SinkWindow
/-
  The code of the two programs around a sink sweep.

  Outside the PCs of the swept function, the program with the sweep output
  has the same code as the program with its input. Every control target of
  that code stays in its own function, and every call enters a function
  start, which the sweep does not move.
-/

namespace BeamcProofs.Opt.Extracted.SinkLayout

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc)
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal (moduleLayout placeFunctions)

theorem forall₂_member {α β : Type} {r : α → β → Prop} {xs : List α} {ys : List β}
    (paired : List.Forall₂ r xs ys) {x : α} (found : x ∈ xs) : ∃ y ∈ ys, r x y := by
  induction paired with
  | nil => cases found
  | @cons a b _ _ head _ ih =>
    rcases List.mem_cons.mp found with rfl | later
    · exact ⟨b, List.mem_cons_self, head⟩
    · obtain ⟨y, member, related⟩ := ih later
      exact ⟨y, List.mem_cons_of_mem _ member, related⟩

theorem forall₂_member_right {α β : Type} {r : α → β → Prop} {xs : List α} {ys : List β}
    (paired : List.Forall₂ r xs ys) {y : β} (found : y ∈ ys) : ∃ x ∈ xs, r x y := by
  induction paired with
  | nil => cases found
  | @cons a b _ _ head _ ih =>
    rcases List.mem_cons.mp found with rfl | later
    · exact ⟨a, List.mem_cons_self, head⟩
    · obtain ⟨x, member, related⟩ := ih later
      exact ⟨x, List.mem_cons_of_mem _ member, related⟩

theorem moduleLayout_member {p : ssa.SsaProgram} {m : Nat} {g : ssa.SsaFunction} {b : Nat}
    (located : (g, b) ∈ moduleLayout p m) : g ∈ p.functions.val ∧ g.mod_atom.val = m := by
  change (g, b) ∈ placeFunctions (p.functions.val.filter (fun f => f.mod_atom.val == m)) 0 at located
  have member := List.mem_filter.mp (CoreToFullSsa.placeFunctions_fst_mem located)
  exact ⟨member.1, beq_iff_eq.mp member.2⟩

open Lean Elab Tactic in
local elab "unfold_rewrite_control" : tactic => do
  let mod := `BeamcProofs.Opt.FullPassSound.Layout
  let ns := `BeamcProofs.Opt.FullPassSound
  let control := mkIdent (Lean.mkPrivateNameCore mod (ns.append `rewriteControl))
  let edge := mkIdent (Lean.mkPrivateNameCore mod (ns.append `rewriteEdge))
  evalTactic (← `(tactic| simp only [rewriteBlock, $control:ident, $edge:ident, id_eq, List.map_id]))

theorem rewriteBlock_identity (block : Block) : rewriteBlock id id block = block := by
  have edgeIdentity (edge : Edge) :
      (⟨edge.target, edge.arguments.map fun (slot, value) => (slot, value)⟩ : Edge) = edge := by
    cases edge
    simp [show (fun pair : Nat × Operand => (pair.1, pair.2)) = id from funext fun p => by cases p; rfl]
  cases block
  · rename_i body
    cases body
    simp [rewriteBlock]
  · rename_i term
    cases term <;> unfold_rewrite_control
    rw [edgeIdentity, edgeIdentity]
  · exact rewriteBlock_id_id _

/-- A function lowered against two linker tables that agree by the identity
has the same code in both programs. -/
theorem identical_code {source target : Program} {g : ssa.SsaFunction} {base : Nat}
    {link newLink : CoreToFullSsa.Link} (moved : ReferenceLinkRelocation (fun _ => id) g g link newLink)
    (before : ReferenceFunctionCode source g base) (after : ReferenceFunctionCode target g base)
    (resolveBefore : before.resolve = fun _ => none) (resolveAfter : after.resolve = fun _ => none)
    (linkBefore : before.link = link) (linkAfter : after.link = newLink)
    {pc : Nat} (inside : before.cfg.contains pc) :
    (target.blocks g.mod_atom.val)[pc]? = (source.blocks g.mod_atom.val)[pc]? := by
  have relocation : ReferenceRelocation (fun _ => id) g g base base link newLink :=
    ⟨moved.moduleAtom, rfl, fun _ => rfl, fun _ _ => rfl, moved.callees, moved.exports, moved.closures,
      moved.literals, by first | rfl | (exact moved.funIndex) | (exact relocation.funIndex)⟩
  have entry : after.entry = before.entry := Option.some.inj (after.entryRead.symm.trans before.entryRead)
  obtain ⟨blk, read, located⟩ := before.instruction_location inside
  rw [read]
  cases located with
  | instruction row column b instruction actual rowAt columnAt position lowered =>
    obtain ⟨actual', placed, decoded⟩ := after.instruction_at rowAt columnAt
    rw [linkAfter, entry, relocation.instruction, ← linkBefore, lowered] at decoded
    rw [position, placed]
    simpa [rewriteBlock_identity] using decoded.symm
  | terminator row b term rowAt position lowered =>
    obtain ⟨term', placed, decoded⟩ := after.terminator_at rowAt
    have relocated := relocation.terminator before.entry.params.val b.term
    rw [resolveBefore, linkBefore] at lowered
    rw [resolveAfter, linkAfter, entry] at decoded
    rw [decoded, lowered] at relocated
    simp only [Option.map_some, rewriteBlock_identity, Option.some.injEq] at relocated
    rw [position, placed, relocated]

section Program

variable {core : ssa.SsaProgram} {fi : Usize} {g g' : ssa.SsaFunction} {moves : U32}

/-- Every placement of a sweep keeps its place, except the swept one. -/
theorem sweep_placement (sourceAt : core.functions.val[fi.val]? = some g) (sweep : Sweep g g' moves)
    {x y : ssa.SsaFunction × Nat} (paired : FunctionPlacement (sweepReplacement sourceAt sweep) x y) :
    (x = (g, (sweepReplacement sourceAt sweep).referenceBase) ∧
      y = (g', (sweepReplacement sourceAt sweep).referenceBase)) ∨
      (y = x ∧ (x.1.mod_atom.val ≠ g.mod_atom.val ∨ blockPc x.1 x.2 x.1.blocks.val.length ≤
        (sweepReplacement sourceAt sweep).referenceBase ∨
        blockPc g (sweepReplacement sourceAt sweep).referenceBase g.blocks.val.length ≤ x.2)) := by
  cases paired with
  | otherModule other => exact .inr ⟨rfl, .inl other⟩
  | before prior => exact .inr ⟨rfl, .inr (.inl prior)⟩
  | @after h b _ later =>
    refine .inr ⟨?_, .inr (.inr later)⟩
    have same := sweep.width (sweepReplacement sourceAt sweep).referenceBase
    change (h, blockPc g' _ g'.blocks.val.length + (b - blockPc g _ g.blocks.val.length)) = (h, b)
    rw [same]
    congr 1
    change blockPc g _ g.blocks.val.length ≤ b at later
    omega
  | selected => exact .inl ⟨rfl, rfl⟩

/-- The linker tables of the two programs agree by the identity for every function. -/
theorem sweep_program_link (sourceAt : core.functions.val[fi.val]? = some g) (sweep : Sweep g g' moves)
    {external : Exports} {source : Program} (lowered : CoreToFullSsa.program (funIndex := none) core external = some source)
    (h : ssa.SsaFunction) :
    ReferenceLinkRelocation (fun _ => id) h h (CoreToFullSsa.programLink (funIndex := none) core)
      (CoreToFullSsa.programLink (funIndex := none) (sweptProgram core fi g')) := by
  let run := sweepReplacement sourceAt sweep
  have relocates := sweep_relocates sourceAt sweep
  refine ⟨rfl, run.linked_callee relocates, run.linked_export_ids, ?_, run.linked_literals, by first | rfl | (exact moved.funIndex) | (exact relocation.funIndex)⟩
  rw [sweep_closures sourceAt sweep lowered]
  exact PcLayout.closure_signatures _ _

/-- **Outside the swept function the code is the same.** -/
theorem sweep_outside_code (sourceAt : core.functions.val[fi.val]? = some g) (sweep : Sweep g g' moves)
    {external : Exports} {source target : Program}
    (lowered : CoreToFullSsa.program (funIndex := none) core external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (sweptProgram core fi g') external = some target) {m pc : Nat}
    (outside : ¬ (m = g.mod_atom.val ∧ (sweepReplacement sourceAt sweep).referenceBase ≤ pc ∧
      pc < blockPc g (sweepReplacement sourceAt sweep).referenceBase g.blocks.val.length)) :
    (target.blocks m)[pc]? = (source.blocks m)[pc]? := by
  let run := sweepReplacement sourceAt sweep
  have moduleG : g'.mod_atom.val = g.mod_atom.val := by rw [sweep.metadata]
  have widthEq := sweep.width run.referenceBase
  have unchanged {h : ssa.SsaFunction} {b : Nat} (inSource : (h, b) ∈ moduleLayout core m)
      (inTarget : (h, b) ∈ moduleLayout (sweptProgram core fi g') m)
      (inside : b ≤ pc ∧ pc < blockPc h b h.blocks.val.length) :
      (target.blocks m)[pc]? = (source.blocks m)[pc]? := by
    obtain ⟨memberS, moduleS⟩ := moduleLayout_member inSource
    obtain ⟨memberT, _⟩ := moduleLayout_member inTarget
    obtain ⟨codeS, resolveS, linkS⟩ := linked_reference_function_at lowered memberS (moduleS ▸ inSource)
    obtain ⟨codeT, resolveT, linkT⟩ := linked_reference_function_at after memberT (moduleS ▸ inTarget)
    have contains : codeS.cfg.contains pc := by
      change b ≤ pc ∧ pc < b + codeS.compiled.size
      rw [← codeS.end_pc]
      exact inside
    rw [← moduleS]
    exact identical_code (sweep_program_link sourceAt sweep lowered h) codeS codeT resolveS resolveT linkS linkT
      contains
  cases readS : (source.blocks m)[pc]? with
  | some blk =>
    obtain ⟨h, b, code, _, moduleH, located, _, _, low, atOffset⟩ := linked_reference_pc_origin lowered readS
    obtain ⟨y, inTarget, paired⟩ := forall₂_member (run.located_functions m) located
    have bound : pc < blockPc h b h.blocks.val.length := by
      rw [code.end_pc]
      have := (Array.getElem?_eq_some_iff.mp atOffset).1
      omega
    rcases sweep_placement sourceAt sweep paired with ⟨same, _⟩ | ⟨rfl, _⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      exact (outside ⟨moduleH.symm, low, bound⟩).elim
    · rw [← readS]
      exact unchanged located inTarget ⟨low, bound⟩
  | none =>
    cases readT : (target.blocks m)[pc]? with
    | none => rfl
    | some blk =>
      obtain ⟨h, b, code, _, moduleH, located, _, _, low, atOffset⟩ := linked_reference_pc_origin after readT
      obtain ⟨x, inSource, paired⟩ := forall₂_member_right (run.located_functions m) located
      have bound : pc < blockPc h b h.blocks.val.length := by
        rw [code.end_pc]
        have := (Array.getElem?_eq_some_iff.mp atOffset).1
        omega
      rcases sweep_placement sourceAt sweep paired with ⟨_, same⟩ | ⟨rfl, _⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
        rw [widthEq] at bound
        exact (outside ⟨moduleH.symm.trans moduleG, low, bound⟩).elim
      · rw [← readT, ← readS]
        exact unchanged inSource located ⟨low, bound⟩

end Program

section Relation

variable {g g' : ssa.SsaFunction} {moves : U32} (sweep : Sweep g g' moves) (base : Nat) (entry : List ssa.ValId)

/-- The PCs of the swept function in the first program. -/
def SweepRange (p : Point) : Prop :=
  p.modAtom = g.mod_atom.val ∧ base ≤ p.pc ∧ p.pc < blockPc g base g.blocks.val.length

/-- The length of the prefix a sweep inserts in front of a row. -/
def prefixLen (r : Nat) : Nat := ((sweep.queued.val[r]?).map (·.val.length)).getD 0

/-- Position `k` of a source row and position `i` of its output row: the
source waits at the row entry while the output runs the inserted prefix, and
then each kept position moves past the prefix and the removed boxes. -/
def RowRel (r k i : Nat) : Prop :=
  (k = 0 ∧ i < prefixLen sweep r) ∨ i = prefixLen sweep r + Compaction.position (sweep.keepOf r) k

/-- Related points: the same point outside the swept function, related row
positions inside it. -/
def SweepRel (sp tp : Point) : Prop :=
  tp.modAtom = sp.modAtom ∧
    ((¬ SweepRange (g := g) base sp ∧ tp.pc = sp.pc) ∨
      (SweepRange (g := g) base sp ∧ ∃ (r : Nat) (blk : ssa.SsaBlock) (k i : Nat), g.blocks.val[r]? = some blk ∧
        k ≤ blk.instrs.val.length ∧ sp.pc = blockPc g base r + k ∧ tp.pc = blockPc g' base r + i ∧
        RowRel sweep r k i))

/-- A box the sweep inserts at position `j` of row `r`. -/
def Inserted (r j : Nat) (y : ssa.SsaInstr) : Prop :=
  ∃ row, sweep.queued.val[r]? = some row ∧ row.val[j]? = some y

/-- A moved result is live after its own insertion, and in the inserted
prefix of a row whose boxes read it. Every other value is live. -/
def LiveAt (r i : Nat) (v : ssa.ValId) : Prop :=
  ∀ r' j' y', Inserted sweep r' j' y' → Movable y' v →
    (r = r' ∧ j' < i) ∨ (i < prefixLen sweep r ∧ ∃ j y, Inserted sweep r j y ∧ v ∈ movedOperands y)

/-- The registers live at a point of the second program. -/
def SweepLive (tp : Point) (x : Nat) : Prop :=
  ∀ (r : Nat) (blk : ssa.SsaBlock) (i : Nat) (v : ssa.ValId), tp.modAtom = g.mod_atom.val →
    g'.blocks.val[r]? = some blk → i ≤ blk.instrs.val.length → tp.pc = blockPc g' base r + i →
    CoreToFullSsa.slot entry v = x → LiveAt sweep r i v

end Relation

open Lean Elab Tactic in
local elab "unfold_call_successors" : tactic => do
  let mod := `BeamcProofs.Opt.FullPassSound.ReachingDefs
  let decl := mkIdent (Lean.mkPrivateNameCore mod (`BeamcProofs.Opt.FullPassSound.callSuccessors))
  evalTactic (← `(tactic| simp only [controlSuccessors, $decl:ident]))

/-- A terminator that resumes at the next PC has it as a successor. -/
theorem resumes_successor {term : Term} (resumes : SinkLock.ResumesNext term) (pc : Nat) :
    ∃ writes, (pc + 1, writes) ∈ controlSuccessors pc [] term := by
  cases term <;> simp only [SinkLock.ResumesNext] at resumes
  case checkReductions => exact ⟨[], by simp [controlSuccessors]⟩
  all_goals
    rename_i mode
    cases mode with
    | tail => exact (resumes rfl).elim
    | keep dst => exact ⟨[dst], by unfold_call_successors; simp⟩
    | keepMany dsts => exact ⟨dsts, by unfold_call_successors; simp⟩

section Tables

variable {core : ssa.SsaProgram} {fi : Usize} {g g' : ssa.SsaFunction} {moves : U32}

theorem rowRel_zero (sweep : Sweep g g' moves) (r : Nat) : RowRel sweep r 0 0 := by
  by_cases positive : 0 < prefixLen sweep r
  · exact .inl ⟨rfl, positive⟩
  · exact .inr (by simp [Compaction.position]; omega)

/-- A function start is related to itself. -/
theorem entry_rel (sourceAt : core.functions.val[fi.val]? = some g) (sweep : Sweep g g' moves)
    (zero : ∃ blk, g.blocks.val[0]? = some blk) {p : Point} (entry : ReferenceEntry core p) :
    SweepRel sweep (sweepReplacement sourceAt sweep).referenceBase p p := by
  refine ⟨rfl, ?_⟩
  by_cases inRange : SweepRange (g := g) (sweepReplacement sourceAt sweep).referenceBase p
  · right
    refine ⟨inRange, ?_⟩
    obtain ⟨h, located⟩ := entry
    obtain ⟨_, moduleH⟩ := moduleLayout_member located
    obtain ⟨y, _, paired⟩ := forall₂_member ((sweepReplacement sourceAt sweep).located_functions p.modAtom) located
    have atBase : p.pc = (sweepReplacement sourceAt sweep).referenceBase := by
      rcases sweep_placement sourceAt sweep paired with ⟨same, _⟩ | ⟨_, other | before | after⟩
      · exact (Prod.mk.inj same).2
      · exact (other (moduleH.trans inRange.1)).elim
      · have := FullPassSound.reference_blockPc_add_base h p.pc h.blocks.val.length
        have := inRange.2.1
        change blockPc h p.pc h.blocks.val.length ≤ _ at before
        omega
      · have := inRange.2.2
        change _ ≤ p.pc at after
        omega
    obtain ⟨blk, zeroAt⟩ := zero
    exact ⟨0, blk, 0, 0, zeroAt, Nat.zero_le _, by rw [atBase]; rfl, by rw [atBase]; rfl, rowRel_zero sweep 0⟩
  · exact .inl ⟨inRange, rfl⟩

/-- The code of a lowered program reads its local call targets from function starts. -/
theorem lowered_direct_entry {external : Exports} {program : Program}
    (lowered : CoreToFullSsa.program (funIndex := none) core external = some program) {m pc : Nat} {blk : Block}
    (read : (program.blocks m)[pc]? = some blk) : DirectEntry core m blk := by
  obtain ⟨h, b, code, _, moduleH, _, resolve, link, low, atOffset⟩ := linked_reference_pc_origin lowered read
  have contains : code.cfg.contains pc := by
    change b ≤ pc ∧ pc < b + code.compiled.size
    have := (Array.getElem?_eq_some_iff.mp atOffset).1
    omega
  obtain ⟨blk', read', located⟩ := code.instruction_location contains
  rw [moduleH, read] at read'
  cases Option.some.inj read'
  exact moduleH ▸ located.direct_entry link resolve

theorem sweep_calls_fixed (sourceAt : core.functions.val[fi.val]? = some g) (sweep : Sweep g g' moves)
    (zero : ∃ blk, g.blocks.val[0]? = some blk) {external : Exports} {program : Program}
    (lowered : CoreToFullSsa.program (funIndex := none) core external = some program) {m pc : Nat} {term : Term}
    (read : (program.blocks m)[pc]? = some (.control term)) :
    SinkLock.CallsFixed (SweepRel sweep (sweepReplacement sourceAt sweep).referenceBase) m term := by
  have direct := lowered_direct_entry lowered read
  cases term
  case callDirect target _ _ => exact entry_rel sourceAt sweep zero direct
  case callWorker target _ _ _ => exact entry_rel sourceAt sweep zero direct
  all_goals trivial

/-- The two programs have the same tables, whose entries are related to themselves. -/
theorem sweep_tables (sourceAt : core.functions.val[fi.val]? = some g) (sweep : Sweep g g' moves)
    (zero : ∃ blk, g.blocks.val[0]? = some blk) {external : Exports} {source target : Program}
    (entries : ReferenceExternalEntries core external)
    (lowered : CoreToFullSsa.program (funIndex := none) core external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (sweptProgram core fi g') external = some target) :
    SinkLock.SameTables (SweepRel sweep (sweepReplacement sourceAt sweep).referenceBase) source target := by
  let run := sweepReplacement sourceAt sweep
  have identity : PcLayout.exports (fun _ => id) external = external := by
    funext m n a
    unfold PcLayout.exports
    cases external m n a <;> rfl
  have tables := run.reference_tables (sweep_relocates sourceAt sweep) (sweep_closures sourceAt sweep lowered)
    lowered (by rw [identity]; exact after)
  have exportsId : PcLayout.exports (fun _ => id) source.exports = source.exports := by
    funext m n a
    unfold PcLayout.exports
    cases source.exports m n a <;> rfl
  have closuresId : PcLayout.closures (fun _ => id) source.funs = source.funs := by
    funext m n
    unfold PcLayout.closures
    cases source.funs m n <;> rfl
  refine ⟨tables.1.trans exportsId, tables.2.1.trans closuresId, fun m n arity pc lookup => ?_,
    fun m i entry lookup => ?_⟩
  · exact entry_rel sourceAt sweep zero (linked_reference_function_entry lowered entries lookup)
  · exact entry_rel sourceAt sweep zero (linked_reference_closure_entry lowered lookup)

/-- Every successor of a PC outside the swept function stays outside it. -/
theorem sweep_outside_successor (sourceAt : core.functions.val[fi.val]? = some g) (sweep : Sweep g g' moves)
    {external : Exports} {program : Program}
    (lowered : CoreToFullSsa.program (funIndex := none) core external = some program) {m pc : Nat} {blk : Block}
    (read : (program.blocks m)[pc]? = some blk)
    (outside : ¬ SweepRange (g := g) (sweepReplacement sourceAt sweep).referenceBase ⟨m, pc⟩)
    {next : Nat} {writes : List Nat} (member : (next, writes) ∈ referenceSuccessors pc blk) :
    ¬ SweepRange (g := g) (sweepReplacement sourceAt sweep).referenceBase ⟨m, next⟩ := by
  obtain ⟨h, b, code, _, moduleH, located, _, _, low, atOffset⟩ := linked_reference_pc_origin lowered read
  obtain ⟨y, _, paired⟩ := forall₂_member ((sweepReplacement sourceAt sweep).located_functions m) located
  have contains : code.cfg.contains pc := by
    change b ≤ pc ∧ pc < b + code.compiled.size
    have := (Array.getElem?_eq_some_iff.mp atOffset).1
    omega
  have edge : code.cfg.edge pc next writes := by
    change (next, writes) ∈ (match (program.blocks h.mod_atom.val)[pc]? with
      | none => []
      | some (.prim body) => primitiveSuccessors pc [] body
      | some (.control term) => controlSuccessors pc [] term
      | some (.ext body) => extSuccessors pc [] body)
    rw [moduleH, read]
    cases blk <;> exact member
  have within := code.closed.successor contains edge
  change b ≤ next ∧ next < b + code.compiled.size at within
  rw [← code.end_pc] at within
  have bound : pc < blockPc h b h.blocks.val.length := by
    rw [code.end_pc]
    have := (Array.getElem?_eq_some_iff.mp atOffset).1
    omega
  rintro ⟨sameModule, aboveBase, belowEnd⟩
  change _ ≤ next at aboveBase
  change next < _ at belowEnd
  rcases sweep_placement sourceAt sweep paired with ⟨same, _⟩ | ⟨_, other | before | after⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact outside ⟨moduleH.symm, low, bound⟩
  · exact other (moduleH.trans sameModule)
  · change blockPc h b h.blocks.val.length ≤ _ at before
    omega
  · change _ ≤ b at after
    omega

end Tables

theorem position_range (f : ssa.SsaFunction) (base : Nat) {r : Nat} {blk : ssa.SsaBlock}
    (rowAt : f.blocks.val[r]? = some blk) {i : Nat} (within : i ≤ blk.instrs.val.length) :
    base ≤ blockPc f base r + i ∧ blockPc f base r + i < blockPc f base f.blocks.val.length := by
  obtain ⟨inside, rowEq⟩ := List.getElem?_eq_some_iff.mp rowAt
  have low := FullPassSound.reference_blockPc_add_base f base r
  have gap := blockPc_gap' f base inside (Nat.le_refl _)
  rw [rowEq] at gap
  omega

section Outside

variable {core : ssa.SsaProgram} {fi : Usize} {g g' : ssa.SsaFunction} {moves : U32}

/-- Outside the swept function, every register is live. -/
theorem sweepLive_outside (sweep : Sweep g g' moves) {base : Nat} {entry : List ssa.ValId} {tp : Point}
    (outside : ¬ SweepRange (g := g) base tp) (x : Nat) : SweepLive sweep base entry tp x := by
  intro r blk i v moduleAt rowAt within pcAt _
  exfalso
  have range := position_range g' base rowAt within
  rw [sweep.width] at range
  exact outside ⟨moduleAt, pcAt ▸ range.1, pcAt ▸ range.2⟩

/-- **Outside the swept function the runs step in lockstep.** -/
theorem sweep_outside_lock (sourceAt : core.functions.val[fi.val]? = some g) (sweep : Sweep g g' moves)
    (zero : ∃ blk, g.blocks.val[0]? = some blk) {external : Exports} {source target : Program}
    (entries : ReferenceExternalEntries core external)
    (lowered : CoreToFullSsa.program (funIndex := none) core external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (sweptProgram core fi g') external = some target)
    {entry : List ssa.ValId} (runtime : Runtime World) {s t : State World}
    (related : SinkLock.Related (SweepRel sweep (sweepReplacement sourceAt sweep).referenceBase)
      (SweepLive sweep (sweepReplacement sourceAt sweep).referenceBase entry) s t)
    (outside : ¬ SweepRange (g := g) (sweepReplacement sourceAt sweep).referenceBase s.frame.point) :
    SinkLock.LockStep (SweepRel sweep (sweepReplacement sourceAt sweep).referenceBase)
      (SweepLive sweep (sweepReplacement sourceAt sweep).referenceBase entry)
      (FullSsa.step runtime source s) (FullSsa.step runtime target t) := by
  have samePoint : t.frame.point = s.frame.point := by
    obtain ⟨sameModule, ⟨_, samePc⟩ | ⟨inside, _⟩⟩ := related.frame.point
    · cases hs : s.frame.point
      cases ht : t.frame.point
      rw [hs, ht] at sameModule samePc
      simp_all
    · exact (outside inside).elim
  have allLive (p : Point) (outsideP : ¬ SweepRange (g := g) (sweepReplacement sourceAt sweep).referenceBase p)
      (x : Nat) := sweepLive_outside sweep (entry := entry) outsideP x
  have sameRegs : ∀ x, t.frame.regs x = s.frame.regs x := fun x =>
    related.frame.regs x (allLive _ (samePoint ▸ outside) x)
  have readT : (target.blocks t.currentModule)[t.frame.point.pc]? =
      (source.blocks s.currentModule)[s.frame.point.pc]? := by
    change (target.blocks t.frame.point.modAtom)[t.frame.point.pc]? = (source.blocks s.frame.point.modAtom)[s.frame.point.pc]?
    rw [samePoint]
    exact sweep_outside_code sourceAt sweep lowered after outside
  have moduleEq : t.currentModule = s.currentModule := related.module
  have pcEq : t.frame.point.pc = s.frame.point.pc := by rw [samePoint]
  unfold FullSsa.step
  rw [readT]
  cases readS : (source.blocks s.currentModule)[s.frame.point.pc]? with
  | none => exact SinkLock.LockStep.stuck _
  | some blk =>
    simp only
    have shape := reference_code_shape lowered readS
    have successorOutside {next : Nat} {writes : List Nat} (member : (next, writes) ∈ referenceSuccessors s.frame.point.pc blk) :
        ¬ SweepRange (g := g) (sweepReplacement sourceAt sweep).referenceBase ⟨s.currentModule, next⟩ :=
      sweep_outside_successor sourceAt sweep lowered readS outside member
    have relSelf (next : Nat) (outsideNext : ¬ SweepRange (g := g) (sweepReplacement sourceAt sweep).referenceBase
        ⟨s.currentModule, next⟩) :
        SweepRel sweep (sweepReplacement sourceAt sweep).referenceBase ⟨s.currentModule, next⟩ ⟨s.currentModule, next⟩ :=
      ⟨rfl, .inl ⟨outsideNext, rfl⟩⟩
    have liveNow (x : Nat) : SweepLive sweep (sweepReplacement sourceAt sweep).referenceBase entry t.frame.point x :=
      allLive _ (samePoint ▸ outside) x
    cases blk with
    | ext _ => first
      | exact False.elim (FullPassSound.Gvn.reference_code_shape lowered readS)
    | prim body =>
      refine related.primitive runtime rfl rfl rfl (fun operand _ n _ => liveNow _) ⟨?_, fun x _ => .inr (liveNow x), ?_⟩
      · rw [pcEq]
        exact relSelf _ (successorOutside (writes := body.replacements) (by simp [referenceSuccessors, primitiveSuccessors]))
      · cases failing : body.failBlock with
        | none => exact .inl ⟨rfl, rfl⟩
        | some exit =>
          refine .inr ⟨exit, exit, rfl, rfl, relSelf _ (successorOutside (writes := []) ?_), fun x _ => liveNow x⟩
          simp [referenceSuccessors, primitiveSuccessors, failing]
    | control term =>
      simp only [FullSsa.exec]
      by_cases conditional : ∃ c y n, term = .condBr c y n
      · obtain ⟨c, y, n, rfl⟩ := conditional
        exact related.conditional runtime c (fun operand _ n _ => liveNow _)
          ⟨rfl, relSelf _ (successorOutside (writes := y.arguments.map Prod.fst)
            (by simp [referenceSuccessors, controlSuccessors])), fun x _ => .inr (liveNow x)⟩
          ⟨rfl, relSelf _ (successorOutside (writes := n.arguments.map Prod.fst)
            (by simp [referenceSuccessors, controlSuccessors])), fun x _ => .inr (liveNow x)⟩
      · have plain : ∀ c y n, term ≠ .condBr c y n := fun c y n same => conditional ⟨c, y, n, same⟩
        refine related.plainTerm runtime (sweep_tables sourceAt sweep zero entries lowered after) term shape plain
          (sweep_calls_fixed sourceAt sweep zero lowered readS) (fun operand _ n _ => liveNow _) fun resumes => ?_
        obtain ⟨writes, member⟩ := resumes_successor resumes s.frame.point.pc
        have nextOutside := successorOutside (writes := writes) member
        refine ⟨?_, ?_, fun x _ => ?_, related.frame.handlers, related.frame.caught⟩
        · change SweepRel sweep _ ⟨s.currentModule, s.frame.point.pc + 1⟩ ⟨t.currentModule, t.frame.point.pc + 1⟩
          rw [moduleEq, pcEq]
          exact relSelf _ nextOutside
        · exact related.frame.module
        · exact sameRegs x

end Outside

end BeamcProofs.Opt.Extracted.SinkLayout
