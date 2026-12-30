import BeamcProofs.Opt.Extracted.SinkPrograms
import BeamcProofs.Opt.Extracted.SinkReach
import BeamcProofs.Opt.FullPassSound.Gvn.ReferenceReachable
/-
  The rows of a sink sweep's output and an inserted box.

  An output row is the inserted prefix followed by the kept instructions.
  A value used in a row stays live past its prefix. At an inserted box, the
  second run computes the value the first run holds since the box's original
  position, so it steps silently and the states stay related
  (`cover_inserted`).
-/

namespace BeamcProofs.Opt.Extracted.SinkLayout

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc)
open Compaction (blockOperands)

section Rows

variable {g g' : ssa.SsaFunction} {moves : U32} (sweep : Sweep g g' moves)

/-- An output row is its inserted prefix followed by its kept instructions. -/
theorem Sweep.row {r : Nat} {blk : ssa.SsaBlock} (rowAt : g.blocks.val[r]? = some blk) :
    ∃ (prefixRow : Instructions) (installed : ssa.SsaBlock),
      sweep.queued.val[r]? = some prefixRow ∧ g'.blocks.val[r]? = some installed ∧
      installed.term = blk.term ∧ installed.params = blk.params ∧
      installed.instrs.val = prefixRow.val ++ Compaction.compact (sweep.keepOf r) blk.instrs.val ∧
      prefixLen sweep r = prefixRow.val.length := by
  obtain ⟨prefixRow, installed, bucket, installedAt, shape, instrs, _⟩ := sweep.keepOf_spec rowAt
  refine ⟨prefixRow, installed, bucket, installedAt, by rw [shape], by rw [shape], instrs, ?_⟩
  simp [prefixLen, bucket]

/-- Two inserted boxes at the same place are the same box. -/
theorem Inserted.unique {r j : Nat} {y y' : ssa.SsaInstr} (first : Inserted sweep r j y)
    (second : Inserted sweep r j y') : y = y' := by
  obtain ⟨row, bucket, at_⟩ := first
  obtain ⟨row', bucket', at'⟩ := second
  cases Option.some.inj (bucket.symm.trans bucket')
  exact Option.some.inj (at_.symm.trans at')

theorem Inserted.below {r j : Nat} {y : ssa.SsaInstr} (inserted : Inserted sweep r j y) :
    j < prefixLen sweep r := by
  obtain ⟨row, bucket, at_⟩ := inserted
  simp only [prefixLen, bucket, Option.map_some, Option.getD_some]
  exact (List.getElem?_eq_some_iff.mp at_).1

theorem Movable.same_dst {instr : ssa.SsaInstr} {v w : ssa.ValId} (first : Movable instr v)
    (second : Movable instr w) : v = w := by
  have one := first.dests
  rw [second.dests] at one
  exact (List.singleton_inj.mp one).symm

/-- A value used in a row moves, if at all, into that row. -/
theorem Sweep.used_moved (bound : g.blocks.val.length < 2 ^ 32) {r : Nat} {v : ssa.ValId}
    (used : UsedIn g v r) {r' j' : Nat} {y' : ssa.SsaInstr} (inserted : Inserted sweep r' j' y')
    (movable : Movable y' v) : r' = r := by
  obtain ⟨row, bucket, at_⟩ := inserted
  obtain ⟨dst, u, isMovable, recorded, notMany, uIs⟩ := sweep.inserted_use_block bucket at_
  cases movable.same_dst isMovable
  have here := use_block_holds_uses bound sweep.uses recorded notMany used
  omega

/-- Past its prefix, a row keeps live every value it uses. -/
theorem Sweep.used_live (bound : g.blocks.val.length < 2 ^ 32) {r i : Nat} {v : ssa.ValId}
    (used : UsedIn g v r) (past : prefixLen sweep r ≤ i) : LiveAt sweep r i v := by
  intro r' j' y' inserted movable
  have same := sweep.used_moved bound used inserted movable
  subst same
  exact .inl ⟨rfl, by have := inserted.below sweep; omega⟩

/-- Entering a row keeps live only what the edge source keeps live or the
edge writes; side exits never enter a row with a prefix. -/
theorem LiveAt.step {r i : Nat} {v : ssa.ValId} (later : LiveAt sweep r (i + 1) v)
    {y : ssa.SsaInstr} {dst : ssa.ValId} (here : Inserted sweep r i y) (movable : Movable y dst)
    (other : v ≠ dst) : LiveAt sweep r i v := by
  intro r' j' y' inserted movable'
  rcases later r' j' y' inserted movable' with ⟨same, before⟩ | ⟨inside, reader⟩
  · subst same
    by_cases last : j' = i
    · subst last
      cases here.unique sweep inserted
      exact (other (movable'.same_dst movable)).elim
    · exact .inl ⟨rfl, by omega⟩
  · exact .inr ⟨by omega, reader⟩

end Rows

/-- The side exit an instruction lowers to. -/
theorem side_exit_of_lowering {ins : ssa.SsaInstr} {fb : ssa.BlockId}
    (which : match ins with
      | .UnboxI64 _ _ fail | .IntDiv _ _ _ fail | .IntRem _ _ _ fail => fb = fail
      | .Add _ _ _ (some fail) | .Sub _ _ _ (some fail) | .Mul _ _ _ (some fail)
      | .Prim _ _ _ (some fail) => fb = fail
      | _ => False) : MergeBlocksPreds.sideExit ins = some fb := by
  cases ins <;> simp_all [MergeBlocksPreds.sideExit]
  all_goals
    rename_i exit
    cases exit <;> simp_all

section Live

variable {g g' : ssa.SsaFunction} {moves : U32} (sweep : Sweep g g' moves) {base : Nat} {entry : List ssa.ValId}

/-- A point of an output row past its prefix keeps live every value the row uses. -/
theorem used_slot_live (bound : g.blocks.val.length < 2 ^ 32) {tp : Point} {r i : Nat} {installed : ssa.SsaBlock}
    (installedAt : g'.blocks.val[r]? = some installed) (within : i ≤ installed.instrs.val.length)
    (tAt : tp = ⟨g.mod_atom.val, blockPc g' base r + i⟩) (past : prefixLen sweep r ≤ i)
    {w : ssa.ValId} (used : UsedIn g w r) : SweepLive sweep base entry tp (CoreToFullSsa.slot entry w) := by
  intro r' blk' i' v _ rowAt' within' pcAt slotEq
  have same := CoreToFullSsa.slot_injective _ slotEq
  subst same
  rw [tAt] at pcAt
  obtain ⟨rfl, rfl⟩ := pc_eq installedAt rowAt' within within' pcAt
  exact sweep.used_live bound used past

/-- Every register a lowered instruction of a row reads is a use of the row. -/
theorem instruction_read_used {f : ssa.SsaFunction} {site : alloc.vec.Vec U32} (uses : opt.sink.use_blocks f = ok site)
    {base' : Nat} {link : CoreToFullSsa.Link} {r k : Nat} {blk : ssa.SsaBlock} {ins : ssa.SsaInstr}
    (rowAt : f.blocks.val[r]? = some blk) (insAt : blk.instrs.val[k]? = some ins) {actual : Block}
    (lowered : CoreToFullSsa.instr f base' entry ins link = some actual) {n : Nat}
    (read : n ∈ (blockOperands actual).flatMap operandSlots) :
    ∃ w, n = CoreToFullSsa.slot entry w ∧ UsedIn f w r := by
  rw [lowered_instruction_read_slots lowered] at read
  obtain ⟨w, member, rfl⟩ := List.mem_map.mp read
  obtain ⟨listed, _⟩ := use_blocks_visits uses r blk rowAt
  obtain ⟨computed, run⟩ := listed k ins insAt
  refine ⟨w, rfl, blk, rowAt, .inl ⟨k, ins, computed, insAt, run, ?_⟩⟩
  rw [opt_instr_uses_eq run]
  exact member

/-- Every register a lowered terminator of a row reads is a use of the row. -/
theorem terminator_read_used {f : ssa.SsaFunction} {site : alloc.vec.Vec U32} (uses : opt.sink.use_blocks f = ok site)
    {base' : Nat} {resolve : ssa.FuncId → Option Nat} {link : CoreToFullSsa.Link} {r : Nat} {blk : ssa.SsaBlock}
    (rowAt : f.blocks.val[r]? = some blk) {actual : Term}
    (lowered : CoreToFullSsa.term f base' entry resolve blk.term link = some actual) {n : Nat}
    (read : n ∈ (controlOperands actual).flatMap operandSlots) :
    ∃ w, n = CoreToFullSsa.slot entry w ∧ UsedIn f w r := by
  have listed := lowered_terminator_read_slots lowered read
  obtain ⟨w, inList, rfl⟩ := List.mem_map.mp listed
  obtain ⟨_, computed, run⟩ := use_blocks_visits uses r blk rowAt
  have notSwitch : ∀ selector kind cases default args, blk.term ≠ .Switch selector kind cases default args := by
    intro selector kind cases default args isSwitch
    rw [isSwitch] at lowered
    simp [CoreToFullSsa.term] at lowered
  refine ⟨w, rfl, blk, rowAt, .inr ⟨computed, run, ?_⟩⟩
  rw [opt_term_uses_eq notSwitch run]
  exact inList

theorem operand_live_of_slots {live : Point → Nat → Prop} {point : Point} {operands : List Operand}
    (slots : ∀ n ∈ operands.flatMap operandSlots, live point n) :
    ∀ operand ∈ operands, SinkLock.OperandLive live point operand := by
  intro operand member n isParam
  apply slots
  exact List.mem_flatMap.mpr ⟨operand, member, by rw [isParam]; simp [operandSlots]⟩

end Live

section Rank

variable {g g' : ssa.SsaFunction} {moves : U32} (sweep : Sweep g g' moves) (base : Nat)

/-- A point in the inserted prefix of an output row. -/
def InPrefix (tp : Point) : Prop :=
  tp.modAtom = g.mod_atom.val ∧ ∃ (r : Nat) (installed : ssa.SsaBlock) (i : Nat), g'.blocks.val[r]? = some installed ∧
    i ≤ installed.instrs.val.length ∧ i < prefixLen sweep r ∧ tp.pc = blockPc g' base r + i

/-- Past the end of the output function no point is in a prefix. -/
theorem prefix_exit (tp : Point) : ∃ n, ¬ InPrefix sweep base ⟨tp.modAtom, tp.pc + n⟩ := by
  refine ⟨blockPc g' base g'.blocks.val.length, ?_⟩
  rintro ⟨_, r, installed, i, installedAt, within, _, pcEq⟩
  have := position_range g' base installedAt within
  simp only at pcEq
  omega

/-- The number of inserted boxes the output run still has to execute before
it leaves the prefix it is in. -/
noncomputable def prefixRank {World : Type} (t : State World) : Nat := by
  classical
  exact Nat.find (prefix_exit sweep base t.frame.point)

/-- **An inserted step lowers the prefix rank.** -/
theorem prefixRank_drop {World : Type} {t t' : State World} (inPrefix : InPrefix sweep base t.frame.point)
    (next : t'.frame.point = ⟨t.frame.point.modAtom, t.frame.point.pc + 1⟩) :
    prefixRank sweep base t' < prefixRank sweep base t := by
  classical
  unfold prefixRank
  have exits := Nat.find_spec (prefix_exit sweep base t.frame.point)
  generalize Nat.find (prefix_exit sweep base t.frame.point) = k at exits ⊢
  cases k with
  | zero => exact (exits (by simpa using inPrefix)).elim
  | succ k =>
    have bound : Nat.find (prefix_exit sweep base t'.frame.point) ≤ k := by
      apply Nat.find_le
      rw [next]
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using exits
    omega

end Rank

section Cover

variable {core : ssa.SsaProgram} {fi : Usize} {g g' : ssa.SsaFunction} {moves : U32}
  {sourceAt : core.functions.val[fi.val]? = some g} {sweep : Sweep g g' moves}
  {source target : Program}
  (codeS : ReferenceFunctionCode source g (sweepReplacement sourceAt sweep).referenceBase)
  (codeT : ReferenceFunctionCode target g' (sweepReplacement sourceAt sweep).referenceBase)

theorem entry_same : codeT.entry.params.val = codeS.entry.params.val := by
  have targetHead := codeT.entryRead
  have sourceHead := codeS.entryRead
  rw [List.head?_eq_getElem?] at targetHead sourceHead
  have params := sweep.sameRows.params 0
  rw [targetHead, sourceHead] at params
  simp only [Option.map_some, Option.some.injEq] at params
  rw [params]

variable {external : Exports} (lowered : CoreToFullSsa.program (funIndex := none) core external = some source)
  (linkS : codeS.link = CoreToFullSsa.programLink (funIndex := none) core)
  (linkT : codeT.link = CoreToFullSsa.programLink (funIndex := none) (sweptProgram core fi g'))
include lowered linkS linkT

theorem target_instruction (ins : ssa.SsaInstr) :
    CoreToFullSsa.instr g' (sweepReplacement sourceAt sweep).referenceBase codeT.entry.params.val ins codeT.link =
      (CoreToFullSsa.instr g (sweepReplacement sourceAt sweep).referenceBase codeS.entry.params.val ins codeS.link).map
        (rewriteInstructionExits id (startPc g g' (sweepReplacement sourceAt sweep).referenceBase)) := by
  have moved := sweep_link_relocation sourceAt sweep lowered
  rw [← linkS, ← linkT] at moved
  rw [entry_same codeS codeT]
  exact sweep.sameRows.instruction moved _ _ ins

theorem target_terminator (resolveS : codeS.resolve = fun _ => none) (resolveT : codeT.resolve = fun _ => none)
    (term : ssa.SsaTerm) :
    CoreToFullSsa.term g' (sweepReplacement sourceAt sweep).referenceBase codeT.entry.params.val codeT.resolve term
        codeT.link =
      (CoreToFullSsa.term g (sweepReplacement sourceAt sweep).referenceBase codeS.entry.params.val codeS.resolve term
        codeS.link).map (shiftTermFor (startPc g g' (sweepReplacement sourceAt sweep).referenceBase) term) := by
  have moved := sweep_link_relocation sourceAt sweep lowered
  rw [← linkS, ← linkT] at moved
  rw [entry_same codeS codeT, resolveS, resolveT]
  exact sweep.sameRows.terminator moved _ _ term

/-- **An inserted box reads what the first run read.** At an inserted box,
the second run reads the operands the box read at its original position,
which are correctly typed, and the first run holds the box's value. -/
theorem inserted_reads (entries : ReferenceExternalEntries core external)
    (resolveS : codeS.resolve = fun _ => none) (unique : UniqueDefs g) (inScope : Scoped g)
    (runtime : Runtime World) {s t : State World}
    (related : SinkLock.Related (SweepRel sweep (sweepReplacement sourceAt sweep).referenceBase)
      (SweepLive sweep (sweepReplacement sourceAt sweep).referenceBase codeS.entry.params.val) s t)
    (reached : ProgramReachable runtime source s)
    {r : Nat} {blk : ssa.SsaBlock} (rowAt : g.blocks.val[r]? = some blk)
    (sAt : s.frame.point = ⟨g.mod_atom.val, blockPc g (sweepReplacement sourceAt sweep).referenceBase r⟩)
    {i : Nat} (tAt : t.frame.point = ⟨g.mod_atom.val, blockPc g' (sweepReplacement sourceAt sweep).referenceBase r + i⟩)
    (small : i < prefixLen sweep r) :
    ∃ (y : ssa.SsaInstr) (dst : ssa.ValId) (op : Prim) (inputs : List FullVal) (value : FullVal),
      Inserted sweep r i y ∧ Movable y dst ∧
      CoreToFullSsa.codeAt target t = some (.prim ⟨op, (movedOperands y).map
        (CoreToFullSsa.operand codeS.entry.params.val), [CoreToFullSsa.slot codeS.entry.params.val dst], none⟩) ∧
      ((movedOperands y).map (CoreToFullSsa.operand codeS.entry.params.val)).mapM (Operand.read t.frame.regs) =
        some inputs ∧
      SinkSimulation.ReadValue t.process op inputs value ∧
      s.frame.regs (CoreToFullSsa.slot codeS.entry.params.val dst) = some value := by
  obtain ⟨prefixRow, installed, bucket, installedAt, _, _, instrs, lengthIs⟩ := sweep.row rowAt
  obtain ⟨y, yAt⟩ : ∃ y, prefixRow.val[i]? = some y :=
    ⟨_, List.getElem?_eq_getElem (by rw [← lengthIs]; exact small)⟩
  have inserted : Inserted sweep r i y := ⟨prefixRow, bucket, yAt⟩
  obtain ⟨bs, ks, original, dst, site, positionKeeps⟩ := sweep.inserted_site bucket yAt
  -- The first run sits at the entry of the destination row, inside the window.
  have inside : (sweepReplacement sourceAt sweep).referenceBase ≤ s.frame.point.pc ∧
      s.frame.point.pc < blockPc g (sweepReplacement sourceAt sweep).referenceBase g.blocks.val.length := by
    have := position_range g (sweepReplacement sourceAt sweep).referenceBase rowAt (Nat.zero_le _)
    rw [sAt]
    simpa using this
  obtain ⟨initial, args, run⟩ := reachable_reference_run sourceAt lowered entries codeS linkS resolveS rfl reached
    (by change s.frame.point.modAtom = _; rw [sAt]) inside
  have reachedRow : Reach g r := ReferenceRun.reach codeS run rowAt (Nat.zero_le _) (by rw [sAt]; rfl)
  obtain ⟨operandsStable, resultStable⟩ := site.stable unique inScope reachedRow
  obtain ⟨op, inputs, value, early, loweredS, readS, resultS, readValue, cursor⟩ :=
    site.window_value codeS operandsStable resultStable positionKeeps run (.inr (by rw [sAt]))
  -- The second run executes the same lowered box.
  have yInstalled : installed.instrs.val[i]? = some y := by
    rw [instrs, List.getElem?_append_left (by rw [← lengthIs]; exact small), yAt]
  obtain ⟨actual, placed, loweredT⟩ := codeT.instruction_at installedAt yInstalled
  rw [target_instruction codeS codeT lowered linkS linkT, loweredS] at loweredT
  have actualIs : actual = .prim ⟨op, (movedOperands y).map (CoreToFullSsa.operand codeS.entry.params.val),
      [CoreToFullSsa.slot codeS.entry.params.val dst], none⟩ := by
    simp only [Option.map_some, Option.some.injEq] at loweredT
    rw [← loweredT]
    simp [rewriteInstructionExits, rewriteBlock]
  have codeAtT : CoreToFullSsa.codeAt target t = some actual := by
    change (target.blocks t.frame.point.modAtom)[t.frame.point.pc]? = _
    rw [tAt]
    have moduleG : g'.mod_atom.val = g.mod_atom.val := by rw [sweep.metadata]
    rw [← moduleG]
    exact placed
  -- It reads the operands the first run holds.
  have liveOperand : ∀ v ∈ movedOperands y,
      t.frame.regs (CoreToFullSsa.slot codeS.entry.params.val v) =
        s.frame.regs (CoreToFullSsa.slot codeS.entry.params.val v) := by
    intro v member
    apply related.frame.regs
    intro r' blk' i' v' moduleAt rowAt' within pcAt slotEq
    have sameV := CoreToFullSsa.slot_injective _ slotEq
    subst sameV
    rw [tAt] at pcAt
    obtain ⟨rfl, rfl⟩ := pc_eq installedAt rowAt' (Nat.le_of_lt (List.getElem?_eq_some_iff.mp yInstalled).1)
      within pcAt
    intro r'' j'' y'' _ _
    exact .inr ⟨small, i, y, inserted, member⟩
  have readT := (read_operands_same liveOperand).trans readS
  have sameHeap : t.process.heap = s.process.heap := by
    have same := related.process
    unfold ProgramSimulation.SameProcess at same
    simpa using (congrArg Process.heap same).symm
  have readValueT : SinkSimulation.ReadValue t.process op inputs value :=
    readValue.replay fun address ctx member live => by
      obtain ⟨later, found, same⟩ := cursor address ctx member live
      exact ⟨later, by rw [sameHeap]; exact found, same⟩
  exact ⟨y, dst, op, inputs, value, inserted, site.movable, codeAtT.trans (by rw [actualIs]), readT, readValueT,
    resultS⟩

/-- **An inserted box steps silently.** At an inserted box, the second run
computes the value the first run already holds, which the K-2c2a window
supplies, and the states stay related. -/
theorem cover_inserted (entries : ReferenceExternalEntries core external)
    (resolveS : codeS.resolve = fun _ => none) (unique : UniqueDefs g) (inScope : Scoped g)
    (runtime : Runtime World) {s t : State World}
    (related : SinkLock.Related (SweepRel sweep (sweepReplacement sourceAt sweep).referenceBase)
      (SweepLive sweep (sweepReplacement sourceAt sweep).referenceBase codeS.entry.params.val) s t)
    (reached : ProgramReachable runtime source s)
    {r : Nat} {blk : ssa.SsaBlock} (rowAt : g.blocks.val[r]? = some blk)
    (sAt : s.frame.point = ⟨g.mod_atom.val, blockPc g (sweepReplacement sourceAt sweep).referenceBase r⟩)
    {i : Nat} (tAt : t.frame.point = ⟨g.mod_atom.val, blockPc g' (sweepReplacement sourceAt sweep).referenceBase r + i⟩)
    (small : i < prefixLen sweep r) :
    ∃ t', FullSsa.step runtime target t = .next [] t' ∧
      SinkLock.Related (SweepRel sweep (sweepReplacement sourceAt sweep).referenceBase)
        (SweepLive sweep (sweepReplacement sourceAt sweep).referenceBase codeS.entry.params.val) s t' ∧
      prefixRank sweep (sweepReplacement sourceAt sweep).referenceBase t' <
        prefixRank sweep (sweepReplacement sourceAt sweep).referenceBase t := by
  obtain ⟨y, dst, op, inputs, value, inserted, movable, codeAtT, readT, readValueT, resultS⟩ :=
    inserted_reads codeS codeT lowered linkS linkT entries resolveS unique inScope runtime related reached rowAt sAt
      tAt small
  obtain ⟨prefixRow, installed, bucket, installedAt, _, _, instrs, lengthIs⟩ := sweep.row rowAt
  have yInstalled : installed.instrs.val[i]? = some y := by
    obtain ⟨row, bucket', yAt⟩ := inserted
    cases Option.some.inj (bucket.symm.trans bucket')
    rw [instrs, List.getElem?_append_left (by rw [← lengthIs]; exact small), yAt]
  refine ⟨_, SinkSimulation.eval_step runtime target t readT readValueT codeAtT, ⟨?_, related.stack, related.process,
    related.handlers, related.saved⟩, prefixRank_drop sweep _ ⟨by rw [tAt], r, installed, i, installedAt,
      Nat.le_of_lt (List.getElem?_eq_some_iff.mp yInstalled).1, small, by rw [tAt]⟩
      (by simp [State.advance, State.atPc, State.withRegs])⟩
  -- The states stay related, with the box's result now live.
  refine ⟨?_, ?_, ?_, related.frame.handlers, related.frame.caught⟩
  · refine ⟨by simp [State.advance, State.atPc, State.withRegs, tAt, sAt], .inr ⟨?_, r, blk, 0, i + 1, rowAt,
      Nat.zero_le _, by rw [sAt]; rfl, by simp [State.advance, State.atPc, State.withRegs, tAt]; omega, ?_⟩⟩
    · rw [sAt]
      have := position_range g (sweepReplacement sourceAt sweep).referenceBase rowAt (Nat.zero_le _)
      exact ⟨rfl, by simpa using this.1, by simpa using this.2⟩
    · by_cases more : i + 1 < prefixLen sweep r
      · exact .inl ⟨rfl, more⟩
      · exact .inr (by simp [Compaction.position]; omega)
  · simp [State.advance, State.atPc, State.withRegs, tAt, sAt]
  · intro x isLive
    simp only [State.advance, State.atPc, State.withRegs, RegFile.write]
    split
    · rename_i written
      rw [← written, resultS]
    · rename_i notWritten
      apply related.frame.regs
      intro r' blk' i' v moduleAt rowAt' within pcAt slotEq
      rw [tAt] at pcAt
      obtain ⟨rfl, rfl⟩ := pc_eq installedAt rowAt' (Nat.le_of_lt (List.getElem?_eq_some_iff.mp yInstalled).1)
        within pcAt
      cases Option.some.inj (installedAt.symm.trans rowAt')
      have later := isLive r installed (i + 1) v (by simp [State.advance, State.atPc, State.withRegs, tAt])
        installedAt (by rw [instrs, List.length_append, ← lengthIs]; omega)
        (by simp [State.advance, State.atPc, State.withRegs, tAt]; omega) slotEq
      exact later.step sweep inserted movable (fun same => notWritten (by rw [← same]; exact slotEq))

end Cover

end BeamcProofs.Opt.Extracted.SinkLayout
