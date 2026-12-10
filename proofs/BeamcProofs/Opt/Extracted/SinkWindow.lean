import BeamcProofs.Opt.Extracted.SinkEdges
/-
  The source window of a moved box.

  A sweep moves a box from position `ks` of row `bs` to the front of a row
  `bt` whose only incoming edge is an arm of `bs`. The source program keeps
  the box in place, so between the box and the entry of `bt` the source has
  already computed the result that the target computes only on entering
  `bt`. This window of PCs has a single door: every reference edge into it
  leaves the box itself (`MoveSite.window_entry`). Inside it, no edge writes a
  value that is neither defined after the box nor a parameter of `bt`
  (`MoveSite.window_step`). So a reference run inside the window went through
  the box and still holds what the box read and wrote (`window_history`).
-/

namespace BeamcProofs.Opt.Extracted.SinkLayout

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc)
open MergeBlocksPreds (sideExit exitTargets armTargets blockTargets armTargets_eq)

/-- A box moved from position `ks` of row `bs` into row `bt`, which has the
arm of `bs` as its only incoming edge. -/
structure MoveSite (f : ssa.SsaFunction) (bs ks bt : Nat) (original : ssa.SsaBlock) (instr : ssa.SsaInstr)
    (dst : ssa.ValId) : Prop where
  rowAt : f.blocks.val[bs]? = some original
  instrAt : original.instrs.val[ks]? = some instr
  movable : Movable instr dst
  inside : bt < f.blocks.val.length
  nonentry : bt ≠ 0
  distinct : bt ≠ bs
  others : ∀ x blk, f.blocks.val[x]? = some blk → x ≠ bs → bt ∉ blockTargets blk
  noExit : bt ∉ exitTargets original

/-- The source window of a moved box: the PCs after it in its row, and the
entry of its destination row. -/
def MoveSite.Window {f : ssa.SsaFunction} {bs ks bt : Nat} {original : ssa.SsaBlock} {instr : ssa.SsaInstr}
    {dst : ssa.ValId} (_ : MoveSite f bs ks bt original instr dst) (base pc : Nat) : Prop :=
  (∃ k, ks < k ∧ k ≤ original.instrs.val.length ∧ pc = blockPc f base bs + k) ∨ pc = blockPc f base bt

/-- **The window has one door.** A reference edge that enters the window of a
moved box leaves the box itself and lands right after it. -/
theorem MoveSite.window_entry {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) {bs ks bt : Nat} {original : ssa.SsaBlock}
    {instr : ssa.SsaInstr} {dst : ssa.ValId} (site : MoveSite f bs ks bt original instr dst)
    {p q : Nat} {writes : List Nat} (inside : code.cfg.contains p) (edge : code.cfg.edge p q writes)
    (into : site.Window base q) (outside : ¬ site.Window base p) :
    p = blockPc f base bs + ks ∧ q = blockPc f base bs + (ks + 1) := by
  have ksInside := (List.getElem?_eq_some_iff.mp site.instrAt).1
  obtain ⟨btBlk, btAt⟩ : ∃ blk, f.blocks.val[bt]? = some blk := ⟨_, List.getElem?_eq_getElem site.inside⟩
  rcases edge_shape code inside edge with
    ⟨row, col, blk, instr', rowAt, colAt, position, ⟨advance, _⟩ | ⟨target, exit, within, landed, _⟩⟩ |
    ⟨row, blk, rowAt, position, id, member, tblk, targetAt, landed, _, notSwitch⟩
  · have colInside := (List.getElem?_eq_some_iff.mp colAt).1
    rcases into with ⟨k, later, bounded, atK⟩ | atBt
    · obtain ⟨sameRow, sameCol⟩ := pc_eq rowAt site.rowAt (i := col + 1) (by omega) bounded
        (by rw [← atK, advance, position, Nat.add_assoc])
      subst sameRow
      cases Option.some.inj (rowAt.symm.trans site.rowAt)
      by_cases beyond : ks < col
      · exact (outside (.inl ⟨col, beyond, by omega, position⟩)).elim
      · have : col = ks := by omega
        subst this
        exact ⟨position, by rw [advance, position, Nat.add_assoc]⟩
    · have := (pc_eq (base := base) rowAt btAt (i := col + 1) (i' := 0) (by omega) (Nat.zero_le _)
        (by rw [← Nat.add_assoc, ← position, ← advance, atBt, Nat.add_zero])).2
      omega
  · obtain ⟨targetBlk, targetAt⟩ : ∃ blk, f.blocks.val[target.val]? = some blk :=
      ⟨_, List.getElem?_eq_getElem within⟩
    rcases into with ⟨k, later, bounded, atK⟩ | atBt
    · have := (pc_eq targetAt site.rowAt (i := 0) (Nat.zero_le _) bounded (by rw [← atK, landed]; rfl)).2
      omega
    · have sameTarget := (pc_eq targetAt btAt (i := 0) (i' := 0) (Nat.zero_le _) (Nat.zero_le _)
        (by rw [← atBt, landed])).1
      have member := exitTargets_mem colAt exit
      rw [sameTarget] at member
      by_cases fromSource : row = bs
      · subst fromSource
        cases Option.some.inj (rowAt.symm.trans site.rowAt)
        exact (site.noExit member).elim
      · exact (site.others row blk rowAt fromSource (List.mem_append_left _ member)).elim
  · obtain ⟨targetIn, _⟩ := List.getElem?_eq_some_iff.mp targetAt
    rcases into with ⟨k, later, bounded, atK⟩ | atBt
    · have := (pc_eq targetAt site.rowAt (i := 0) (Nat.zero_le _) bounded (by rw [← atK, landed]; rfl)).2
      omega
    · have sameTarget := (pc_eq targetAt btAt (i := 0) (i' := 0) (Nat.zero_le _) (Nat.zero_le _)
        (by rw [← atBt, landed])).1
      have arm := termTargets_arms member notSwitch
      rw [sameTarget] at arm
      by_cases fromSource : row = bs
      · subst fromSource
        cases Option.some.inj (rowAt.symm.trans site.rowAt)
        exact (outside (.inl ⟨original.instrs.val.length, ksInside, Nat.le_refl _, position⟩)).elim
      · exact (site.others row blk rowAt fromSource (List.mem_append_right _ arm)).elim

/-- Values that no edge inside the window writes: they are not defined after
the box in its row, nor by a parameter of the destination row. -/
def MoveSite.Stable {f : ssa.SsaFunction} {bs ks bt : Nat} {original : ssa.SsaBlock} {instr : ssa.SsaInstr}
    {dst : ssa.ValId} (_ : MoveSite f bs ks bt original instr dst) (v : ssa.ValId) : Prop :=
  (∀ (k : Nat) y, ks < k → original.instrs.val[k]? = some y → v ∉ verifierDestinations y) ∧
    ∀ blk, f.blocks.val[bt]? = some blk → v ∉ blk.params.val

/-- An edge between two PCs of the window leaves a PC after the box and
writes no stable value. -/
theorem MoveSite.window_step {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) {bs ks bt : Nat} {original : ssa.SsaBlock}
    {instr : ssa.SsaInstr} {dst : ssa.ValId} (site : MoveSite f bs ks bt original instr dst)
    {p q : Nat} {writes : List Nat} (inside : code.cfg.contains p) (edge : code.cfg.edge p q writes)
    (from_ : site.Window base p) (into : site.Window base q) :
    (∃ k, ks < k ∧ k ≤ original.instrs.val.length ∧ p = blockPc f base bs + k) ∧
      ∀ v, site.Stable v → CoreToFullSsa.slot code.entry.params.val v ∉ writes := by
  obtain ⟨btBlk, btAt⟩ : ∃ blk, f.blocks.val[bt]? = some blk := ⟨_, List.getElem?_eq_getElem site.inside⟩
  have notSlot {v : ssa.ValId} {list : List ssa.ValId} (absent : v ∉ list) :
      CoreToFullSsa.slot code.entry.params.val v ∉ list.map (CoreToFullSsa.slot code.entry.params.val) := by
    intro member
    obtain ⟨w, wIn, same⟩ := List.mem_map.mp member
    exact absent (CoreToFullSsa.slot_injective _ same ▸ wIn)
  rcases from_ with ⟨k, later, bounded, atK⟩ | atBt
  · refine ⟨⟨k, later, bounded, atK⟩, fun v stable => ?_⟩
    rcases edge_shape code inside edge with
      ⟨row, col, blk, instr', rowAt, colAt, position, ⟨_, wrote⟩ | ⟨_, _, _, _, wrote⟩⟩ |
      ⟨row, blk, rowAt, position, id, _, tblk, targetAt, landed, wrote, _⟩
    · have colInside := (List.getElem?_eq_some_iff.mp colAt).1
      obtain ⟨rfl, rfl⟩ := pc_eq rowAt site.rowAt (Nat.le_of_lt colInside) bounded (position.symm.trans atK)
      cases Option.some.inj (rowAt.symm.trans site.rowAt)
      rw [wrote]
      exact notSlot (stable.1 col instr' later colAt)
    · rw [wrote]
      exact List.not_mem_nil
    · rcases into with ⟨k', _, bounded', atK'⟩ | atBt'
      · have := (pc_eq targetAt site.rowAt (i := 0) (Nat.zero_le _) bounded' (by rw [← atK', landed]; rfl)).2
        omega
      · have sameTarget := (pc_eq targetAt btAt (i := 0) (i' := 0) (Nat.zero_le _) (Nat.zero_le _)
          (by rw [← atBt', landed])).1
        rw [sameTarget] at targetAt
        cases Option.some.inj (targetAt.symm.trans btAt)
        rw [wrote]
        exact notSlot (stable.2 _ btAt)
  · exfalso
    rcases edge_shape code inside edge with
      ⟨row, col, blk, instr', rowAt, colAt, position, ⟨advance, _⟩ | ⟨target, exit, within, landed, _⟩⟩ |
      ⟨row, blk, rowAt, position, id, member, tblk, targetAt, landed, _, notSwitch⟩
    · have colInside := (List.getElem?_eq_some_iff.mp colAt).1
      obtain ⟨rfl, rfl⟩ := pc_eq rowAt btAt (i' := 0) (Nat.le_of_lt colInside) (Nat.zero_le _)
        (position.symm.trans (atBt.trans (Nat.add_zero _).symm))
      rcases into with ⟨k', _, bounded', atK'⟩ | atBt'
      · have := (pc_eq rowAt site.rowAt (i := 0 + 1) (by omega) bounded'
          (by rw [← atK', advance, position])).1
        exact site.distinct this
      · omega
    · obtain ⟨targetBlk, targetAt⟩ : ∃ blk, f.blocks.val[target.val]? = some blk :=
        ⟨_, List.getElem?_eq_getElem within⟩
      rcases into with ⟨k', later', bounded', atK'⟩ | atBt'
      · have := (pc_eq targetAt site.rowAt (i := 0) (Nat.zero_le _) bounded' (by rw [← atK', landed]; rfl)).2
        omega
      · have sameTarget := (pc_eq targetAt btAt (i := 0) (i' := 0) (Nat.zero_le _) (Nat.zero_le _)
          (by rw [← atBt', landed])).1
        have colInside := (List.getElem?_eq_some_iff.mp colAt).1
        obtain ⟨rfl, _⟩ := pc_eq rowAt btAt (i' := 0) (Nat.le_of_lt colInside) (Nat.zero_le _)
          (position.symm.trans (atBt.trans (Nat.add_zero _).symm))
        have member := exitTargets_mem colAt exit
        rw [sameTarget] at member
        exact site.others row blk rowAt (Ne.symm site.distinct ∘ Eq.symm) (List.mem_append_left _ member)
    · rcases into with ⟨k', later', bounded', atK'⟩ | atBt'
      · have := (pc_eq targetAt site.rowAt (i := 0) (Nat.zero_le _) bounded' (by rw [← atK', landed]; rfl)).2
        omega
      · have sameTarget := (pc_eq targetAt btAt (i := 0) (i' := 0) (Nat.zero_le _) (Nat.zero_le _)
          (by rw [← atBt', landed])).1
        obtain ⟨rfl, _⟩ := pc_eq rowAt btAt (i' := 0) (Nat.le_refl _) (Nat.zero_le _)
          (position.symm.trans (atBt.trans (Nat.add_zero _).symm))
        have arm := termTargets_arms member notSwitch
        rw [sameTarget] at arm
        exact site.others row blk rowAt (Ne.symm site.distinct ∘ Eq.symm) (List.mem_append_right _ arm)

/-- **The window remembers the box.** A reference run inside the window of a
moved box went through the box itself. Every stable value still has the
register it had right after the box, and when only position-keeping
instructions follow the box, so does the heap. -/
theorem MoveSite.window_history {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) {bs ks bt : Nat} {original : ssa.SsaBlock}
    {instr : ssa.SsaInstr} {dst : ssa.ValId} (site : MoveSite f bs ks bt original instr dst)
    {runtime : Runtime World} {process : Process World} {args : List FullVal} {callers : List Continuation}
    {state : State World} (run : ReferenceRun code.cfg runtime program process args callers state)
    (inWindow : site.Window base state.frame.point.pc) :
    ∃ earlier first trace, earlier.frame.point.pc = blockPc f base bs + ks ∧
      ReferenceRun code.cfg runtime program process args callers earlier ∧ earlier.frame.handlers = [] ∧
      ssaLocalStep runtime program earlier = .next trace first ∧
      (∀ v, site.Stable v → state.frame.regs (CoreToFullSsa.slot code.entry.params.val v) =
        first.frame.regs (CoreToFullSsa.slot code.entry.params.val v)) ∧
      ((∀ (k : Nat) y, ks < k → original.instrs.val[k]? = some y → opt.sink.keeps_position y = ok true) →
        state.process.heap = first.process.heap) := by
  induction run with
  | entry =>
    exfalso
    obtain ⟨zeroBlk, zeroAt⟩ : ∃ blk, f.blocks.val[0]? = some blk := by
      have head := code.entryRead
      rw [List.head?_eq_getElem?] at head
      exact ⟨_, head⟩
    have startPc : blockPc f base 0 = base := rfl
    obtain ⟨btBlk, btAt⟩ : ∃ blk, f.blocks.val[bt]? = some blk := ⟨_, List.getElem?_eq_getElem site.inside⟩
    change site.Window base base at inWindow
    rcases inWindow with ⟨k, later, bounded, atK⟩ | atBt
    · have := (pc_eq zeroAt site.rowAt (i := 0) (Nat.zero_le _) bounded (by rw [startPc, ← atK]; rfl)).2
      omega
    · exact site.nonentry (pc_eq btAt zeroAt (i := 0) (i' := 0) (Nat.zero_le _) (Nat.zero_le _)
        (by rw [Nat.add_zero, Nat.add_zero, startPc, ← atBt])).1
  | @take before after writes reached transfer edge ih =>
    have inside := reached.functionRun.inFunction code.closed
    have moduleAt : before.currentModule = f.mod_atom.val := reached.functionRun.inModule
    obtain ⟨actual, read, located⟩ := code.instruction_location inside
    have ksInside := (List.getElem?_eq_some_iff.mp site.instrAt).1
    by_cases previous : site.Window base before.frame.point.pc
    · obtain ⟨earlier, first, trace, atBox, earlierRun, empty, boxStep, kept, heapKept⟩ := ih previous
      obtain ⟨⟨k, later, bounded, atK⟩, unwritten⟩ := site.window_step code inside edge previous inWindow
      refine ⟨earlier, first, trace, atBox, earlierRun, empty, boxStep, fun v stable =>
        (transfer.registers.registers.unchanged _ (unwritten v stable)).trans (kept v stable), fun keeps => ?_⟩
      have stable : SinkSimulation.HeapBlock actual := by
        cases located with
        | instruction row col blk instr' actual rowAt colAt position lowered =>
          have colInside := (List.getElem?_eq_some_iff.mp colAt).1
          obtain ⟨rfl, rfl⟩ := pc_eq rowAt site.rowAt (Nat.le_of_lt colInside) bounded (position.symm.trans atK)
          cases Option.some.inj (rowAt.symm.trans site.rowAt)
          exact SinkSimulation.kept_heap_block (keeps col instr' later colAt) lowered
        | terminator row blk term rowAt position lowered =>
          rcases edge_shape code inside edge with
            ⟨row', col', blk', instr'', rowAt', colAt', position', _⟩ |
            ⟨row', blk', rowAt', position', id, member, _⟩
          · have colInside := (List.getElem?_eq_some_iff.mp colAt').1
            obtain ⟨rfl, _⟩ := pc_eq rowAt rowAt' (Nat.le_refl _) (Nat.le_of_lt colInside)
              (position.symm.trans position')
            cases Option.some.inj (rowAt.symm.trans rowAt')
            omega
          · obtain ⟨rfl, _⟩ := pc_eq rowAt rowAt' (Nat.le_refl _) (Nat.le_refl _) (position.symm.trans position')
            cases Option.some.inj (rowAt.symm.trans rowAt')
            exact term_heap_block lowered member
      obtain ⟨_, _, localStep⟩ := transfer.localStepAt (by rw [moduleAt]; exact read) (heap_block_local stable)
      obtain ⟨full, _⟩ := scopedStep_next.mp localStep
      change (match (program.blocks before.currentModule)[before.frame.point.pc]? with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime program before block) = _ at full
      rw [moduleAt, read] at full
      exact (stable.step full).trans (heapKept keeps)
    · obtain ⟨atBox, _⟩ := site.window_entry code inside edge inWindow previous
      have isLocal : ssaLocalBlock actual = true := by
        cases located with
        | instruction row col blk instr' actual rowAt colAt position lowered =>
          have colInside := (List.getElem?_eq_some_iff.mp colAt).1
          obtain ⟨rfl, rfl⟩ := pc_eq rowAt site.rowAt (Nat.le_of_lt colInside) (Nat.le_of_lt ksInside)
            (position.symm.trans atBox)
          cases Option.some.inj (rowAt.symm.trans site.rowAt)
          cases Option.some.inj (colAt.symm.trans site.instrAt)
          obtain ⟨op, operands, projected⟩ := SinkSimulation.Movable.project site.movable f base code.entry.params.val code.link
          rw [projected] at lowered
          cases Option.some.inj lowered
          rfl
        | terminator row blk term rowAt position lowered =>
          obtain ⟨rfl, same⟩ := pc_eq rowAt site.rowAt (Nat.le_refl _) (Nat.le_of_lt ksInside)
            (position.symm.trans atBox)
          cases Option.some.inj (rowAt.symm.trans site.rowAt)
          omega
      obtain ⟨trace, empty, boxStep⟩ := transfer.localStepAt (by rw [moduleAt]; exact read) isLocal
      exact ⟨before, after, trace, atBox, reached, empty, boxStep, fun _ _ => rfl, fun _ => rfl⟩

/-- **The window holds the box's value.** In a reference run inside the window
of a moved box, the box's operands read a value that the box read correctly at
an earlier process, its result register holds that value, and the cursor it
read has not moved since. -/
theorem MoveSite.window_value {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) {bs ks bt : Nat} {original : ssa.SsaBlock}
    {instr : ssa.SsaInstr} {dst : ssa.ValId} (site : MoveSite f bs ks bt original instr dst)
    (operandsStable : ∀ v ∈ movedOperands instr, site.Stable v ∧ v ≠ dst) (resultStable : site.Stable dst)
    (positionKeeps : (∃ dsts args, instr = .Prim dsts .BsGetPosition args none) →
      ∀ (k : Nat) y, ks < k → original.instrs.val[k]? = some y → opt.sink.keeps_position y = ok true)
    {runtime : Runtime World} {process : Process World} {args : List FullVal} {callers : List Continuation}
    {state : State World} (run : ReferenceRun code.cfg runtime program process args callers state)
    (inWindow : site.Window base state.frame.point.pc) :
    ∃ op inputs value early,
      CoreToFullSsa.instr f base code.entry.params.val instr code.link =
        some (.prim ⟨op, (movedOperands instr).map (CoreToFullSsa.operand code.entry.params.val),
          [CoreToFullSsa.slot code.entry.params.val dst], none⟩) ∧
      ((movedOperands instr).map (CoreToFullSsa.operand code.entry.params.val)).mapM
        (Operand.read state.frame.regs) = some inputs ∧
      state.frame.regs (CoreToFullSsa.slot code.entry.params.val dst) = some value ∧
      SinkSimulation.ReadValue early op inputs value ∧ SinkSimulation.KeepsCursor early state.process inputs := by
  obtain ⟨earlier, first, trace, atBox, earlierRun, empty, boxStep, kept, heapKept⟩ :=
    site.window_history code run inWindow
  obtain ⟨op, moved, isPosition, lowered⟩ := site.movable.lowered f base code.entry.params.val code.link
  have inside := earlierRun.functionRun.inFunction code.closed
  have moduleAt : earlier.currentModule = f.mod_atom.val := earlierRun.functionRun.inModule
  have ksInside := (List.getElem?_eq_some_iff.mp site.instrAt).1
  obtain ⟨actual, read, located⟩ := code.instruction_location inside
  have codeAt : (program.blocks earlier.currentModule)[earlier.frame.point.pc]? =
      some (.prim ⟨op, (movedOperands instr).map (CoreToFullSsa.operand code.entry.params.val),
        [CoreToFullSsa.slot code.entry.params.val dst], none⟩) := by
    rw [moduleAt, read]
    cases located with
    | instruction row col blk instr' actual rowAt colAt position lowered' =>
      have colInside := (List.getElem?_eq_some_iff.mp colAt).1
      obtain ⟨rfl, rfl⟩ := pc_eq rowAt site.rowAt (Nat.le_of_lt colInside) (Nat.le_of_lt ksInside)
        (position.symm.trans atBox)
      cases Option.some.inj (rowAt.symm.trans site.rowAt)
      cases Option.some.inj (colAt.symm.trans site.instrAt)
      rw [lowered'] at lowered
      exact lowered
    | terminator row blk term rowAt position _ =>
      obtain ⟨rfl, _⟩ := pc_eq rowAt site.rowAt (Nat.le_refl _) (Nat.le_of_lt ksInside) (position.symm.trans atBox)
      cases Option.some.inj (rowAt.symm.trans site.rowAt)
      omega
  obtain ⟨inputs, value, readInputs, readValue, firstIs⟩ :=
    SinkSimulation.moved_step codeAt moved empty boxStep
  subst firstIs
  have sameOperands : ∀ v ∈ movedOperands instr,
      state.frame.regs (CoreToFullSsa.slot code.entry.params.val v) =
        earlier.frame.regs (CoreToFullSsa.slot code.entry.params.val v) := by
    intro v member
    obtain ⟨stable, different⟩ := operandsStable v member
    rw [kept v stable]
    change (earlier.frame.regs.write _ value) _ = _
    have slotDifferent : CoreToFullSsa.slot code.entry.params.val dst ≠ CoreToFullSsa.slot code.entry.params.val v :=
      fun same => different (CoreToFullSsa.slot_injective _ same).symm
    simp [RegFile.write, slotDifferent]
  refine ⟨op, inputs, value, earlier.process, lowered, (read_operands_same sameOperands).trans readInputs,
    ?_, readValue, ?_⟩
  · rw [kept dst resultStable]
    change (earlier.frame.regs.write _ value) _ = _
    simp [RegFile.write]
  · intro address ctx member live
    cases readValue with
    | integer => simp at member
    | float => simp at member
    | @position address' ctx' found =>
      have heap := heapKept (positionKeeps (isPosition rfl))
      refine ⟨ctx, ?_, rfl⟩
      rw [heap]
      exact live

/-- The source row is the only predecessor of the destination. -/
theorem MoveSite.onlyPred {f : ssa.SsaFunction} {bs ks bt : Nat} {original : ssa.SsaBlock} {instr : ssa.SsaInstr}
    {dst : ssa.ValId} (site : MoveSite f bs ks bt original instr dst) : ∀ x, BlockEdge f x bt → x = bs := by
  intro x ⟨blk, atX, member⟩
  by_contra different
  exact site.others x blk atX different member

/-- In a reached destination row, the operands and the result of a moved box
are stable in its window, and no operand is its result. -/
theorem MoveSite.stable {f : ssa.SsaFunction} {bs ks bt : Nat} {original : ssa.SsaBlock} {instr : ssa.SsaInstr}
    {dst : ssa.ValId} (site : MoveSite f bs ks bt original instr dst) (unique : UniqueDefs f)
    (inScope : Scoped f) (reached : Reach f bt) :
    (∀ v ∈ movedOperands instr, site.Stable v ∧ v ≠ dst) ∧ site.Stable dst := by
  have reachedS := reach_of_unique_pred site.nonentry site.onlyPred reached
  have dominates := dom_of_unique_pred site.nonentry site.onlyPred
  have defined : Defines f dst bs (some ks) := ⟨original, instr, site.rowAt, site.instrAt, by
    rw [site.movable.dests]; exact List.mem_singleton_self _⟩
  obtain ⟨us, listed, usVal⟩ := site.movable.uses
  refine ⟨fun v member => ?_, fun k y later atY isDest => ?_, fun blk atB isParam => ?_⟩
  · rw [← usVal] at member
    obtain ⟨b', p, defines, relation⟩ := inScope bs original site.rowAt reachedS ks instr us site.instrAt listed v member
    refine ⟨⟨fun k' y later atY isDest => ?_, fun blkD atD isParam => ?_⟩, fun same => ?_⟩
    · obtain ⟨rfl, rfl⟩ := defines.unique unique (show Defines f v bs (some k') from ⟨original, y, site.rowAt, atY, isDest⟩)
      rcases relation with ⟨_, earlier⟩ | ⟨different, _⟩
      · have := earlier k' rfl
        omega
      · exact different rfl
    · obtain ⟨rfl, rfl⟩ := defines.unique unique (show Defines f v bt none from ⟨blkD, atD, isParam⟩)
      rcases relation with ⟨same, _⟩ | ⟨_, backwards⟩
      · exact site.distinct same
      · exact site.distinct (dom_antisymm reachedS backwards dominates)
    · subst same
      obtain ⟨rfl, rfl⟩ := defines.unique unique defined
      rcases relation with ⟨_, earlier⟩ | ⟨different, _⟩
      · have := earlier ks rfl
        omega
      · exact different rfl
  · have := (defined.unique unique (show Defines f dst bs (some k) from ⟨original, y, site.rowAt, atY, isDest⟩)).2
    cases this
    omega
  · have := (defined.unique unique (show Defines f dst bt none from ⟨blk, atB, isParam⟩)).2
    cases this

/-- **Every inserted box has a window.** A box that a sweep inserts in front
of a row comes from a position of a row whose arm is the destination's only
incoming edge. A moved position read is followed only by position-keeping
instructions. -/
theorem Sweep.inserted_site {before after : ssa.SsaFunction} {moves : U32} (sweep : Sweep before after moves)
    {target index : Nat} {prefixRow : Instructions} {instr : ssa.SsaInstr}
    (bucket : sweep.queued.val[target]? = some prefixRow) (inserted : prefixRow.val[index]? = some instr) :
    ∃ (bs ks : Nat) (original : ssa.SsaBlock) (dst : ssa.ValId), MoveSite before bs ks target original instr dst ∧
      ((∃ dsts args, instr = .Prim dsts .BsGetPosition args none) →
        ∀ (k : Nat) y, ks < k → original.instrs.val[k]? = some y → opt.sink.keeps_position y = ok true) := by
  obtain ⟨sourceBlock, original, snapshot, originalAt, sameTerm, ⟨origin⟩⟩ :=
    sweep.inserted_origin bucket inserted
  obtain ⟨instr', dst, _, read, isMovable, _, _, onlyPred⟩ := chosen origin.placed origin.decision
  have readAt : original.instrs.val[origin.index.val]? = some instr' := by simpa using read
  rw [origin.instruction] at readAt
  cases Option.some.inj readAt
  have snapTerm : (({ before with blocks := snapshot } : ssa.SsaFunction).blocks.val[sourceBlock.val]?).map
      ssa.SsaBlock.term = (before.blocks.val[sourceBlock.val]?).map ssa.SsaBlock.term := by
    rw [originalAt]
    simpa using sameTerm
  obtain ⟨distinct, nonentry, others, blkS, sourceAt, _, noExit⟩ :=
    only_pred_unique sweep.incoming onlyPred snapTerm
  have targetIs : origin.destination.val = target := origin.targetIndex
  rw [targetIs] at distinct nonentry others noExit
  cases Option.some.inj (sourceAt.symm.trans originalAt)
  have within : target < before.blocks.val.length := by
    have queuedLength : sweep.queued.val.length = before.blocks.val.length := by
      rw [sweep.scanned.bucket_count, sweep.empty, List.length_replicate]
    rw [← queuedLength]
    exact (List.getElem?_eq_some_iff.mp bucket).1
  refine ⟨sourceBlock.val, origin.index.val, original, dst,
    ⟨originalAt, origin.instruction, isMovable, within, nonentry, distinct, others, noExit⟩, ?_⟩
  rintro ⟨dsts, args, rfl⟩ k y later atY
  obtain ⟨y', found, keeps⟩ := chosen_position_suffix origin.placed (by simpa using origin.instruction)
    origin.decision k later (by simpa using (List.getElem?_eq_some_iff.mp atY).1)
  have same : y' = y := Option.some.inj ((by simpa using found : original.instrs.val[k]? = some y').symm.trans atY)
  subst same
  exact keeps

/-- **Production windows.** In every sweep along the actual history of
`sink_boxes` on a verified function of a lowered program, each box inserted
in front of a reached row has a window. Every reference run of any lowering
of the sweep's input inside that window holds the box's correctly read
value in its result register, reads the same operands, and has kept the
cursor the box read. -/
theorem sink_boxes_window_value {input : ssa.SsaProgram} {external : Exports} {source : Program}
    {f : ssa.SsaFunction} (member : f ∈ input.functions.val)
    (lowered : CoreToFullSsa.program input external = some source)
    (accepted : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    {g g' : ssa.SsaFunction} {count moves : U32} (history : Sweeps f g count) (sweep : Sweep g g' moves)
    {target index : Nat} {prefixRow : Instructions} {instr : ssa.SsaInstr}
    (bucket : sweep.queued.val[target]? = some prefixRow) (inserted : prefixRow.val[index]? = some instr)
    (reached : Reach g target) :
    ∃ (bs ks : Nat) (original : ssa.SsaBlock) (dst : ssa.ValId) (site : MoveSite g bs ks target original instr dst),
      ∀ {program : Program} {base : Nat} (code : ReferenceFunctionCode program g base)
        {runtime : Runtime World} {process : Process World} {args : List FullVal} {callers : List Continuation}
        {state : State World}, ReferenceRun code.cfg runtime program process args callers state →
        site.Window base state.frame.point.pc →
        ∃ op inputs value early,
          CoreToFullSsa.instr g base code.entry.params.val instr code.link =
            some (.prim ⟨op, (movedOperands instr).map (CoreToFullSsa.operand code.entry.params.val),
              [CoreToFullSsa.slot code.entry.params.val dst], none⟩) ∧
          ((movedOperands instr).map (CoreToFullSsa.operand code.entry.params.val)).mapM
            (Operand.read state.frame.regs) = some inputs ∧
          state.frame.regs (CoreToFullSsa.slot code.entry.params.val dst) = some value ∧
          SinkSimulation.ReadValue early op inputs value ∧ SinkSimulation.KeepsCursor early state.process inputs := by
  obtain ⟨base, code, _, _⟩ := linked_reference_function lowered member
  have startBound := BeamcProofs.Ssa.verify_code_blocks_bound accepted
  obtain ⟨_, inScope⟩ := history.scoped startBound (verified_scoped code accepted fits edgesFit)
  have unique := history.uniqueDefs (verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify accepted) fits)
  obtain ⟨bs, ks, original, dst, site, positionKeeps⟩ := sweep.inserted_site bucket inserted
  obtain ⟨operandsStable, resultStable⟩ := site.stable unique inScope reached
  refine ⟨bs, ks, original, dst, site, ?_⟩
  intro program base code runtime process args callers state run inWindow
  exact site.window_value code operandsStable resultStable positionKeeps run inWindow

end BeamcProofs.Opt.Extracted.SinkLayout
