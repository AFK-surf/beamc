import BeamcProofs.Opt.Extracted.SinkSweepRows
/-
  Kept code of a sink sweep steps in lockstep.

  A kept instruction and a terminator run the same lowered code in both
  programs, with their side exits and edges moved to the same row entries.
  Every register they read is a use of their row, so it is live past the
  prefix. Their next point keeps live only what is live now, and an edge
  entry keeps live only what the edge writes or what is live now.
-/

namespace BeamcProofs.Opt.Extracted.SinkLayout

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc)
open Compaction (blockOperands)

theorem LiveAt.back {g g' : ssa.SsaFunction} {moves : U32} {sweep : Sweep g g' moves} {r i : Nat} {v : ssa.ValId}
    (later : LiveAt sweep r (i + 1) v) (past : prefixLen sweep r ≤ i) : LiveAt sweep r i v := by
  intro r' j' y' inserted movable
  rcases later r' j' y' inserted movable with ⟨same, _⟩ | ⟨inside, _⟩
  · exact .inl ⟨same, by have := inserted.below sweep; subst same; omega⟩
  · omega

theorem termReads_sub {term : Term} {operand : Operand} (member : operand ∈ SinkLock.termReads term) :
    operand ∈ controlOperands term := by
  cases term <;> simp_all [SinkLock.termReads, controlOperands]

section Kept

variable {core : ssa.SsaProgram} {fi : Usize} {g g' : ssa.SsaFunction} {moves : U32}
  {sourceAt : core.functions.val[fi.val]? = some g} {sweep : Sweep g g' moves}
  {source target : Program}
  (codeS : ReferenceFunctionCode source g (sweepReplacement sourceAt sweep).referenceBase)
  (codeT : ReferenceFunctionCode target g' (sweepReplacement sourceAt sweep).referenceBase)
  {external : Exports} (lowered : CoreToFullSsa.program (funIndex := none) core external = some source)
  (linkS : codeS.link = CoreToFullSsa.programLink (funIndex := none) core)
  (linkT : codeT.link = CoreToFullSsa.programLink (funIndex := none) (sweptProgram core fi g'))
include lowered linkS linkT

set_option quotPrecheck false in
local notation "β" => (sweepReplacement sourceAt sweep).referenceBase
set_option quotPrecheck false in
local notation "Rel" => SweepRel sweep (sweepReplacement sourceAt sweep).referenceBase
set_option quotPrecheck false in
local notation "Live" => SweepLive sweep (sweepReplacement sourceAt sweep).referenceBase codeS.entry.params.val

omit lowered linkS linkT in
/-- The next point of a kept position is related, and keeps live only what
is live now. -/
theorem kept_next {r : Nat} {blk installed : ssa.SsaBlock} (rowAt : g.blocks.val[r]? = some blk)
    (installedAt : g'.blocks.val[r]? = some installed) {k : Nat} (kAt : k < blk.instrs.val.length)
    (kept : sweep.keepOf r k = true) {i : Nat} (iIs : i = prefixLen sweep r + Compaction.position (sweep.keepOf r) k)
    (iAt : i < installed.instrs.val.length) :
    Rel ⟨g.mod_atom.val, blockPc g β r + k + 1⟩ ⟨g.mod_atom.val, blockPc g' β r + i + 1⟩ ∧
      ∀ x, Live ⟨g.mod_atom.val, blockPc g' β r + i + 1⟩ x → Live ⟨g.mod_atom.val, blockPc g' β r + i⟩ x := by
  refine ⟨⟨rfl, .inr ⟨?_, r, blk, k + 1, i + 1, rowAt, kAt, by simp only [Nat.add_assoc], by simp only [Nat.add_assoc], .inr ?_⟩⟩, ?_⟩
  · have := position_range g β rowAt kAt
    exact ⟨rfl, by simp only; omega, by simp only; omega⟩
  · rw [Compaction.position_next, kept]
    simp only [ite_true]
    omega
  · intro x isLive r' blk' i' v moduleAt rowAt' within pcAt slotEq
    simp only at pcAt
    obtain ⟨rfl, rfl⟩ := pc_eq installedAt rowAt' (Nat.le_of_lt iAt) within pcAt
    cases Option.some.inj (installedAt.symm.trans rowAt')
    exact (isLive r installed (i + 1) v moduleAt installedAt iAt (by simp only; omega) slotEq).back (by omega)

omit lowered linkS linkT in
/-- A side exit lands at a related row entry, where nothing live is masked:
no side exit enters a row with a prefix. -/
theorem exit_landing {r : Nat} {blk : ssa.SsaBlock} (rowAt : g.blocks.val[r]? = some blk) {k : Nat}
    {ins : ssa.SsaInstr} (insAt : blk.instrs.val[k]? = some ins) {fb : ssa.BlockId} {fbBlk : ssa.SsaBlock}
    (exit : MergeBlocksPreds.sideExit ins = some fb) (fbAt : g.blocks.val[fb.val]? = some fbBlk)
    {tp : Point} (x : Nat) (isLive : Live ⟨g.mod_atom.val, blockPc g' β fb.val⟩ x) : Live tp x := by
  intro r' blk' i' v moduleAt rowAt' within pcAt slotEq r'' j'' y'' inserted movable
  obtain ⟨fbOut, fbOutAt⟩ : ∃ b, g'.blocks.val[fb.val]? = some b := by
    have := sweep.sameRows.length
    exact ⟨_, List.getElem?_eq_getElem (by rw [this]; exact (List.getElem?_eq_some_iff.mp fbAt).1)⟩
  have atEntry := isLive fb.val fbOut 0 v rfl fbOutAt (Nat.zero_le _) rfl slotEq r'' j'' y'' inserted movable
  rcases atEntry with ⟨_, below⟩ | ⟨positive, j, y, here, _⟩
  · omega
  · exfalso
    obtain ⟨row, bucket, yAt⟩ := here
    obtain ⟨bs, ks, original, dst, site, _⟩ := sweep.inserted_site bucket yAt
    have member := exitTargets_mem insAt exit
    by_cases fromSource : r = bs
    · subst fromSource
      cases Option.some.inj (rowAt.symm.trans site.rowAt)
      exact site.noExit member
    · exact site.others r blk rowAt fromSource (List.mem_append_left _ member)

/-- **A kept instruction steps in lockstep.** -/
theorem cover_kept (bound : g.blocks.val.length < 2 ^ 32) (sourceExternal : ReferenceExternalEntries core external)
    (zero : ∃ blk, g.blocks.val[0]? = some blk)
    {target' : Program} (after : CoreToFullSsa.program (funIndex := none) (sweptProgram core fi g') external = some target')
    (sameTarget : target' = target) (runtime : Runtime World) {s t : State World}
    (related : SinkLock.Related Rel Live s t) {r : Nat} {blk : ssa.SsaBlock} (rowAt : g.blocks.val[r]? = some blk)
    {k : Nat} (kAt : k < blk.instrs.val.length) (kept : sweep.keepOf r k = true)
    (sAt : s.frame.point = ⟨g.mod_atom.val, blockPc g β r + k⟩)
    (tAt : t.frame.point = ⟨g.mod_atom.val, blockPc g' β r +
      (prefixLen sweep r + Compaction.position (sweep.keepOf r) k)⟩) :
    SinkLock.LockStep Rel Live (FullSsa.step runtime source s) (FullSsa.step runtime target t) := by
  subst sameTarget
  obtain ⟨prefixRow, installed, bucket, installedAt, _, _, instrs, lengthIs⟩ := sweep.row rowAt
  obtain ⟨ins, insAt⟩ : ∃ ins, blk.instrs.val[k]? = some ins := ⟨_, List.getElem?_eq_getElem kAt⟩
  generalize iIs : prefixLen sweep r + Compaction.position (sweep.keepOf r) k = i at tAt
  have insAtT : installed.instrs.val[i]? = some ins := by
    rw [instrs, ← iIs, lengthIs, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      Compaction.compact_lookup _ _ _ kept, insAt]
  have iAt := (List.getElem?_eq_some_iff.mp insAtT).1
  obtain ⟨actualS, placedS, loweredS⟩ := codeS.instruction_at rowAt insAt
  obtain ⟨actualT, placedT, loweredT⟩ := codeT.instruction_at installedAt insAtT
  rw [target_instruction codeS codeT lowered linkS linkT, loweredS] at loweredT
  simp only [Option.map_some, Option.some.injEq] at loweredT
  have moduleG : g'.mod_atom.val = g.mod_atom.val := by rw [sweep.metadata]
  have readS : (source.blocks s.currentModule)[s.frame.point.pc]? = some actualS := by
    change (source.blocks s.frame.point.modAtom)[s.frame.point.pc]? = _
    rw [sAt]
    exact placedS
  have readT : (target'.blocks t.currentModule)[t.frame.point.pc]? = some actualT := by
    change (target'.blocks t.frame.point.modAtom)[t.frame.point.pc]? = _
    rw [tAt, ← moduleG]
    exact placedT
  have past : prefixLen sweep r ≤ i := by omega
  have reads : ∀ n ∈ (blockOperands actualS).flatMap operandSlots, Live t.frame.point n := by
    intro n member
    obtain ⟨w, rfl, used⟩ := instruction_read_used sweep.uses rowAt insAt loweredS member
    exact used_slot_live sweep bound installedAt (Nat.le_of_lt iAt) tAt past used
  obtain ⟨nextRel, nextLive⟩ := kept_next codeS rowAt installedAt kAt kept iIs.symm iAt
  have sPc : s.frame.point.pc = blockPc g β r + k := by rw [sAt]
  have tPc : t.frame.point.pc = blockPc g' β r + i := by rw [tAt]
  have sModule : s.currentModule = g.mod_atom.val := by change s.frame.point.modAtom = _; rw [sAt]
  have liveBack : ∀ x, Live ⟨s.currentModule, t.frame.point.pc + 1⟩ x → Live t.frame.point x := by
    intro x isLive
    rw [tAt]
    rw [sModule, tPc] at isLive
    exact nextLive x isLive
  unfold FullSsa.step
  rw [readS, readT]
  cases actualS with
  | ext _ => exact (CoreToFullSsa.instr_not_ext loweredS).elim
  | prim body =>
    rw [← loweredT]
    simp only [rewriteInstructionExits, rewriteBlock, FullSsa.exec]
    refine related.primitive runtime rfl (by simp) rfl (operand_live_of_slots reads) ⟨?_, ?_, ?_⟩
    · rw [sModule, sPc, tPc]
      exact nextRel
    · exact fun x isLive => .inr (liveBack x isLive)
    · cases failing : body.failBlock with
      | none => exact .inl ⟨rfl, by simp⟩
      | some p =>
        obtain ⟨_, _, info⟩ := CoreToFullSsa.instr_prim_info loweredS
        obtain ⟨fb, fbBlk, which, fbAt, pIs⟩ := info p failing
        have exit := side_exit_of_lowering which
        have fbInside := (List.getElem?_eq_some_iff.mp fbAt).1
        refine .inr ⟨p, startPc g g' β p, rfl, by simp, ?_, fun x isLive => ?_⟩
        · rw [pIs, startPc_at g g' β fbInside, sModule]
          have := position_range g β fbAt (Nat.zero_le _)
          exact ⟨rfl, .inr ⟨⟨rfl, by simpa using this.1, by simpa using this.2⟩, fb.val, fbBlk, 0, 0, fbAt,
            Nat.zero_le _, rfl, rfl, rowRel_zero sweep _⟩⟩
        · rw [pIs, startPc_at g g' β fbInside, sModule] at isLive
          exact exit_landing codeS rowAt insAt exit fbAt x isLive
  | control term =>
    have sameT : actualT = .control term := by
      rw [← loweredT]
      simp only [rewriteInstructionExits]
      exact rewriteBlock_identity _
    rw [sameT]
    simp only [FullSsa.exec]
    obtain ⟨_, kinds⟩ := CoreToFullSsa.instr_control_info loweredS
    have plain : ∀ c y n, term ≠ .condBr c y n := by
      intro c y n isCond
      subst isCond
      rcases kinds with ⟨_, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
        ⟨_, _, _, _, _, h⟩ <;> cases h
    refine related.plainTerm runtime (sweep_tables sourceAt sweep zero sourceExternal lowered after) term
      (reference_code_shape lowered readS) plain (sweep_calls_fixed sourceAt sweep zero lowered readS)
      (fun operand member => operand_live_of_slots reads operand (termReads_sub member)) fun _ => ?_
    refine ⟨?_, related.frame.module, fun x isLive => related.frame.regs x (liveBack x (by
      change Live ⟨t.currentModule, t.frame.point.pc + 1⟩ x at isLive
      rwa [related.module] at isLive)), related.frame.handlers, related.frame.caught⟩
    change Rel ⟨s.currentModule, s.frame.point.pc + 1⟩ ⟨t.currentModule, t.frame.point.pc + 1⟩
    rw [related.module, sModule, sPc, tPc]
    exact nextRel

/-- **A terminator steps in lockstep.** Its edges land at related row
entries, where a live register is live now or written by the edge. -/
theorem cover_terminator (bound : g.blocks.val.length < 2 ^ 32)
    (sourceExternal : ReferenceExternalEntries core external) (zero : ∃ blk, g.blocks.val[0]? = some blk)
    (resolveS : codeS.resolve = fun _ => none) (resolveT : codeT.resolve = fun _ => none)
    (after : CoreToFullSsa.program (funIndex := none) (sweptProgram core fi g') external = some target)
    (runtime : Runtime World) {s t : State World}
    (related : SinkLock.Related Rel Live s t) {r : Nat} {blk : ssa.SsaBlock} (rowAt : g.blocks.val[r]? = some blk)
    (sAt : s.frame.point = ⟨g.mod_atom.val, blockPc g β r + blk.instrs.val.length⟩)
    (tAt : t.frame.point = ⟨g.mod_atom.val, blockPc g' β r +
      (prefixLen sweep r + Compaction.position (sweep.keepOf r) blk.instrs.val.length)⟩) :
    SinkLock.LockStep Rel Live (FullSsa.step runtime source s) (FullSsa.step runtime target t) := by
  obtain ⟨prefixRow, installed, bucket, installedAt, termEq, _, instrs, lengthIs⟩ := sweep.row rowAt
  generalize iIs : prefixLen sweep r + Compaction.position (sweep.keepOf r) blk.instrs.val.length = i at tAt
  have iIsLength : i = installed.instrs.val.length := by
    rw [instrs, List.length_append, Compaction.compact_length, ← lengthIs, ← iIs]
  obtain ⟨termS, placedS, loweredS⟩ := codeS.terminator_at rowAt
  obtain ⟨termT, placedT, loweredT⟩ := codeT.terminator_at installedAt
  rw [target_terminator codeS codeT lowered linkS linkT resolveS resolveT, termEq, loweredS] at loweredT
  simp only [Option.map_some, Option.some.injEq] at loweredT
  have moduleG : g'.mod_atom.val = g.mod_atom.val := by rw [sweep.metadata]
  have readS : (source.blocks s.currentModule)[s.frame.point.pc]? = some (.control termS) := by
    change (source.blocks s.frame.point.modAtom)[s.frame.point.pc]? = _
    rw [sAt]
    exact placedS
  have readT : (target.blocks t.currentModule)[t.frame.point.pc]? = some (.control termT) := by
    change (target.blocks t.frame.point.modAtom)[t.frame.point.pc]? = _
    rw [tAt, ← moduleG, iIsLength]
    exact placedT
  have past : prefixLen sweep r ≤ i := by omega
  have reads : ∀ n ∈ (controlOperands termS).flatMap operandSlots, Live t.frame.point n := by
    intro n member
    obtain ⟨w, rfl, used⟩ := terminator_read_used sweep.uses rowAt loweredS member
    exact used_slot_live sweep bound installedAt (by omega) tAt past used
  have sModule : s.currentModule = g.mod_atom.val := by change s.frame.point.modAtom = _; rw [sAt]
  have tPc : t.frame.point.pc = blockPc g' β r + i := by rw [tAt]
  have notSwitch : ∀ selector kind cases default args, blk.term ≠ .Switch selector kind cases default args := by
    intro selector kind cases default args isSwitch
    rw [isSwitch] at loweredS
    simp [CoreToFullSsa.term] at loweredS
  unfold FullSsa.step
  rw [readS, readT]
  simp only [FullSsa.exec]
  -- An edge of the terminator lands at a related row entry, where a live
  -- register is live now or written by the edge.
  have edgeMoved (e : Edge) (member : (e.target, e.arguments.map Prod.fst) ∈ controlSuccessors s.frame.point.pc [] termS) :
      (shiftEdge (startPc g g' β) e).arguments = e.arguments ∧
      Rel ⟨s.currentModule, e.target⟩ ⟨s.currentModule, (shiftEdge (startPc g g' β) e).target⟩ ∧
      ∀ x, Live ⟨s.currentModule, (shiftEdge (startPc g g' β) e).target⟩ x →
        x ∈ e.arguments.map Prod.fst ∨ Live t.frame.point x := by
    obtain ⟨d, dTarget, dBlk, dAt, landed, _⟩ := lowered_terminator_transfer loweredS member
    have dInside := (List.getElem?_eq_some_iff.mp dAt).1
    have shifted : (shiftEdge (startPc g g' β) e).target = blockPc g' β d.val := by
      simp only [shiftEdge, landed, startPc_at g g' β dInside]
    refine ⟨rfl, ?_, fun x isLive => ?_⟩
    · rw [shifted, landed, sModule]
      have := position_range g β dAt (Nat.zero_le _)
      exact ⟨rfl, .inr ⟨⟨rfl, by simpa using this.1, by simpa using this.2⟩, d.val, dBlk, 0, 0, dAt,
        Nat.zero_le _, rfl, rfl, rowRel_zero sweep _⟩⟩
    · right
      rw [shifted, sModule] at isLive
      intro r' blk' i' v moduleAt rowAt' within pcAt slotEq
      rw [tPc] at pcAt
      obtain ⟨rfl, rfl⟩ := pc_eq installedAt rowAt' (by omega) within pcAt
      intro r'' j'' y'' inserted movable
      obtain ⟨dOut, dOutAt⟩ : ∃ b, g'.blocks.val[d.val]? = some b := by
        have := sweep.sameRows.length
        exact ⟨_, List.getElem?_eq_getElem (by rw [this]; exact dInside)⟩
      rcases isLive d.val dOut 0 v rfl dOutAt (Nat.zero_le _) rfl slotEq r'' j'' y'' inserted movable with
        ⟨_, below⟩ | ⟨_, j, y, here, reads⟩
      · omega
      · obtain ⟨row, bucket', yAt⟩ := here
        obtain ⟨bs, ks, original, dst, site, _⟩ := sweep.inserted_site bucket' yAt
        have fromRow : r = bs := site.onlyPred r ⟨blk, rowAt, List.mem_append_right _ (termTargets_arms dTarget notSwitch)⟩
        subst fromRow
        obtain ⟨us, listed, usVal⟩ := site.movable.uses
        have used : UsedIn g v r := ⟨original, site.rowAt, .inl ⟨ks, y, us, site.instrAt, listed, by rw [usVal]; exact reads⟩⟩
        exact sweep.used_live bound used past r'' j'' y'' inserted movable
  by_cases conditional : ∃ c y n, termS = .condBr c y n
  · obtain ⟨c, y, n, rfl⟩ := conditional
    have yMember : (y.target, y.arguments.map Prod.fst) ∈ controlSuccessors s.frame.point.pc [] (.condBr c y n) := by
      simp [controlSuccessors]
    have nMember : (n.target, n.arguments.map Prod.fst) ∈ controlSuccessors s.frame.point.pc [] (.condBr c y n) := by
      simp [controlSuccessors]
    have targets : BeamcProofs.Ssa.termTargets blk.term ≠ [] := by
      obtain ⟨d, dTarget, _⟩ := lowered_terminator_transfer loweredS yMember
      intro empty
      rw [empty] at dTarget
      cases dTarget
    have shiftedT : termT = .condBr c (shiftEdge (startPc g g' β) y) (shiftEdge (startPc g g' β) n) := by
      rw [← loweredT]
      simp [shiftTermFor, targets, shiftTerm]
    rw [shiftedT]
    exact related.conditional runtime c (fun operand member => operand_live_of_slots reads operand (termReads_sub member))
      (edgeMoved y yMember) (edgeMoved n nMember)
  · have plain : ∀ c y n, termS ≠ .condBr c y n := fun c y n same => conditional ⟨c, y, n, same⟩
    have sameT : termT = termS := by
      rw [← loweredT]
      unfold shiftTermFor
      split
      · rfl
      · cases termS <;> first | rfl | exact (plain _ _ _ rfl).elim
    rw [sameT]
    rw [resolveS] at loweredS
    have shape := CoreToFullSsa.term_shape_of_some loweredS
    refine related.plainTerm runtime (sweep_tables sourceAt sweep zero sourceExternal lowered after) termS
      (reference_code_shape lowered readS) plain (sweep_calls_fixed sourceAt sweep zero lowered readS)
      (fun operand member => operand_live_of_slots reads operand (termReads_sub member)) fun resumes => ?_
    exfalso
    rcases shape with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨c, y, n, rfl, _⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
      ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩
    all_goals simp [SinkLock.ResumesNext] at resumes

end Kept

end BeamcProofs.Opt.Extracted.SinkLayout
