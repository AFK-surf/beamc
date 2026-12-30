import BeamcProofs.Opt.FullPassSound.Licm.ControlGraph
import BeamcProofs.Opt.FullPassSound.Gvn.ReferenceValues

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem)
open Spec FullMachine FullSsa
open BeamcProofs.Ssa (edgeOf termTargets)
open Gvn (ReferenceFunctionCode referenceSuccessors verifierDestinations CfgSuccessor PathAvoids)
open Extracted.CoreToFullSsa (blockPc slot)

structure SourcePoint (f : ssa.SsaFunction) where
  row : U32
  block : ssa.SsaBlock
  atRow : f.blocks.val[row.val]? = some block
  column : Nat
  inRow : column ≤ block.instrs.val.length

def SourcePoint.pc {f : ssa.SsaFunction} (base : Nat) (point : SourcePoint f) : Nat :=
  blockPc f base point.row.val + point.column

private theorem block_pc_next {f : ssa.SsaFunction} {row base : Nat} {block : ssa.SsaBlock}
    (found : f.blocks.val[row]? = some block) :
    blockPc f base (row + 1) = blockPc f base row + block.instrs.val.length + 1 := by
  obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp found
  unfold blockPc
  rw [List.take_succ_eq_append_getElem inside, List.foldl_append, same]
  rfl

private theorem block_pc_nondecreasing {f : ssa.SsaFunction} {left right base : Nat}
    (ordered : left ≤ right) (bound : right ≤ f.blocks.val.length) :
    blockPc f base left ≤ blockPc f base right := by
  induction right with
  | zero => have same : left = 0 := by omega
            subst left
            exact Nat.le_refl _
  | succ right ih =>
    by_cases same : left = right + 1
    · rw [same]
    · have earlier := ih (by omega) (by omega)
      rw [block_pc_next (List.getElem?_eq_getElem (by omega : right < f.blocks.val.length))]
      omega

theorem SourcePoint.pc_injective {f : ssa.SsaFunction} {base : Nat} {left right : SourcePoint f}
    (same : left.pc base = right.pc base) : left = right := by
  have ordered (a b : SourcePoint f) (earlier : a.row.val < b.row.val) : a.pc base < b.pc base := by
    have bound := (List.getElem?_eq_some_iff.mp b.atRow).1
    have grows := block_pc_nondecreasing (f := f) (base := base)
      (left := a.row.val + 1) (right := b.row.val) (by omega) (by omega)
    rw [block_pc_next a.atRow] at grows
    have col := a.inRow
    unfold SourcePoint.pc
    omega
  have rows : left.row = right.row := by
    apply UScalar.eq_of_val_eq
    rcases Nat.lt_trichotomy left.row.val right.row.val with first | same | second
    · exact ((Nat.ne_of_lt (ordered left right first)) same).elim
    · exact same
    · exact ((Nat.ne_of_lt (ordered right left second)) same.symm).elim
  have blocks : left.block = right.block := by
    have read := left.atRow
    rw [rows] at read
    exact Option.some.inj (read.symm.trans right.atRow)
  have columns : left.column = right.column := by
    unfold SourcePoint.pc at same
    rw [rows] at same
    exact Nat.add_left_cancel same
  cases left
  cases right
  subst_vars
  rfl

/-- A reference local edge performs exactly one of three source transfers:
a successful instruction, an explicit side exit, or a terminator arm. -/
def SourceTransfer {f : ssa.SsaFunction} (entry : List ssa.ValId)
    (before after : SourcePoint f) (writes : List Nat) : Prop :=
  (after.row = before.row ∧ after.column = before.column + 1 ∧
    ∃ opcode, before.block.instrs.val[before.column]? = some opcode ∧
      writes = (verifierDestinations opcode).map (slot entry)) ∨
  (after.column = 0 ∧ writes = [] ∧
    ∃ opcode, before.block.instrs.val[before.column]? = some opcode ∧
      edgeOf opcode = some after.row ∧ after.block.params.val = []) ∨
  (after.column = 0 ∧ before.column = before.block.instrs.val.length ∧
    after.row ∈ termTargets before.block.term ∧ writes = after.block.params.val.map (slot entry))

theorem SourceTransfer.projects {f : ssa.SsaFunction} {entry : List ssa.ValId}
    {before after : SourcePoint f} {writes : List Nat}
    (takes : SourceTransfer entry before after writes) :
    after.row = before.row ∨ CoreEdge before.block after.row := by
  rcases takes with ⟨row, _⟩ | ⟨_, _, opcode, read, side, _⟩ | ⟨_, _, arm, _⟩
  · exact .inl row
  · exact .inr (.inl ⟨opcode, List.mem_of_getElem? read, side⟩)
  · exact .inr (.inr arm)

theorem ReferenceFunctionCode.source_transfer {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) (before : SourcePoint f)
    {next : Nat} {writes : List Nat} (traverses : code.cfg.edge (before.pc base) next writes) :
    ∃ after : SourcePoint f, after.pc base = next ∧ SourceTransfer code.entry.params.val before after writes := by
  by_cases running : before.column < before.block.instrs.val.length
  · let opcode := before.block.instrs.val[before.column]
    have found : before.block.instrs.val[before.column]? = some opcode := List.getElem?_eq_getElem running
    obtain ⟨actual, compiled, translated⟩ := code.instruction_at before.atRow found
    simp only [FunctionCfg.edge, ReferenceFunctionCode.cfg, FunctionCfg.ofProgram] at traverses
    rw [show (program.blocks f.mod_atom.val)[before.pc base]? = some actual from compiled] at traverses
    have taken : (next, writes) ∈ referenceSuccessors (before.pc base) actual := by
      cases actual <;> exact traverses
    rcases Gvn.lowered_instruction_transfer translated taken with ⟨linear, written⟩ |
        ⟨target, side, valid, address, written, emptyParams⟩
    · refine ⟨{ before with column := before.column + 1, inRow := running }, ?_,
        .inl ⟨rfl, rfl, opcode, found, written⟩⟩
      exact linear.symm
    · let dst := f.blocks.val[target.val]
      have location : f.blocks.val[target.val]? = some dst := List.getElem?_eq_getElem valid
      exact ⟨⟨target, dst, location, 0, Nat.zero_le _⟩,
        by simpa only [SourcePoint.pc, Nat.add_zero] using address.symm,
        .inr (.inl ⟨rfl, written, opcode, found, side, emptyParams dst location⟩)⟩
  · have atExit : before.column = before.block.instrs.val.length := by
      have last := before.inRow
      omega
    obtain ⟨actual, compiled, translated⟩ := code.terminator_at before.atRow
    simp only [FunctionCfg.edge, ReferenceFunctionCode.cfg, FunctionCfg.ofProgram] at traverses
    have matchPc : (program.blocks f.mod_atom.val)[before.pc base]? = some (.control actual) := by
      simpa only [SourcePoint.pc, atExit] using compiled
    rw [matchPc] at traverses
    have taken : (next, writes) ∈ controlSuccessors (before.pc base) [] actual := traverses
    obtain ⟨target, arm, block, atBlock, atTarget, written⟩ :=
      Gvn.lowered_terminator_transfer translated taken
    exact ⟨⟨target, block, atBlock, 0, Nat.zero_le _⟩,
      by simpa only [SourcePoint.pc, Nat.add_zero] using atTarget.symm,
      .inr (.inr ⟨rfl, atExit, arm, written⟩)⟩

private def SourcePoint.movesTo {f : ssa.SsaFunction} {program : Program} {base : Nat}
    (code : ReferenceFunctionCode program f base) (before after : SourcePoint f) : Prop :=
  ∃ writes, code.cfg.edge (before.pc base) (after.pc base) writes ∧
    SourceTransfer code.entry.params.val before after writes

private def ReferenceFunctionCode.entryPoint {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) : SourcePoint f :=
  ⟨0#u32, code.entry, by
    change f.blocks.val[0]? = some code.entry
    simpa only [List.head?_eq_getElem?] using code.entryRead, 0, Nat.zero_le _⟩

theorem ReferenceFunctionCode.lift_source_path {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) {pc : Nat}
    (path : Relation.ReflTransGen (CfgSuccessor code.cfg) base pc) :
    ∃ point : SourcePoint f, point.pc base = pc ∧
      Relation.ReflTransGen (SourcePoint.movesTo code) (ReferenceFunctionCode.entryPoint code) point := by
  induction path with
  | refl => exact ⟨ReferenceFunctionCode.entryPoint code, rfl, .refl⟩
  | tail _ takes ih =>
    obtain ⟨before, address, prefixPath⟩ := ih
    obtain ⟨writes, edge⟩ := takes
    rw [← address] at edge
    obtain ⟨after, address, transfer⟩ := ReferenceFunctionCode.source_transfer code before edge
    exact ⟨after, address, prefixPath.tail ⟨writes, by rwa [address], transfer⟩⟩

/-- An actual reference activation's local walk gives a reachable coordinate
in the exact CFG that production LICM consulted. -/
theorem ReferenceFunctionCode.projects_walk {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) {graph : opt.cfg.Cfg}
    (built : opt.cfg.build f = ok graph) (fits : f.blocks.val.length < 2 ^ 32)
    {argc pc : Nat} {defs : ReachingDefs}
    (walked : DefinitionWalk code.cfg argc pc defs) :
    ∃ point : SourcePoint f, point.pc base = pc ∧ Extracted.Reaches graph.succs point.row.val := by
  induction walked with
  | entry =>
    have here := code.entryRead
    rw [List.head?_eq_getElem?] at here
    refine ⟨⟨0#u32, code.entry, here, 0, Nat.zero_le _⟩, ?_, .entry ?_⟩
    · simp [SourcePoint.pc, blockPc, ReferenceFunctionCode.cfg, FunctionCfg.ofProgram]
    · rw [(Gvn.production_block_successors (Gvn.production_cfg_arrays built).1).1]
      exact (List.getElem?_eq_some_iff.mp here).1
  | take _ traverses ih =>
    obtain ⟨before, atSource, reached⟩ := ih
    rw [← atSource] at traverses
    obtain ⟨after, address, transfer⟩ := ReferenceFunctionCode.source_transfer code before traverses
    refine ⟨after, address, ?_⟩
    rcases transfer.projects with same | edge
    · rw [same]
      exact reached
    · exact source_edge_reachable built fits before.atRow
        (List.getElem?_eq_some_iff.mp after.atRow).1 edge reached

private theorem SourceTransfer.first_inside {fi : Usize} {p q : ssa.SsaProgram}
    {fx fx' : opt.facts.Facts} (round : HoistRound fi p q fx fx')
    (fits : round.source.blocks.val.length < 2 ^ 32)
    (orderFits : round.graph.rpo.val.length < 2 ^ 32)
    {entry : List ssa.ValId} {before after : SourcePoint round.source} {writes : List Nat}
    (takes : SourceTransfer entry before after writes)
    (reachable : Extracted.Reaches round.graph.succs before.row.val)
    (outside : bmem round.body before.row.val = false)
    (inside : bmem round.body after.row.val = true) :
    after.row.val = round.header.val ∧ after.column = 0 := by
  have crosses (edge : CoreEdge before.block after.row) :=
    round.crosses_header fits orderFits before.atRow (List.getElem?_eq_some_iff.mp after.atRow).1
      edge reachable outside inside
  rcases takes with ⟨same, _⟩ | ⟨column, _, op, found, failure, _⟩ | ⟨column, _, branch, _⟩
  · rw [same, outside] at inside
    cases inside
  · exact ⟨crosses (.inl ⟨op, List.mem_of_getElem? found, failure⟩), column⟩
  · exact ⟨crosses (.inr branch), column⟩

structure FirstLoopEntrance {fi : Usize} {p q : ssa.SsaProgram}
    {fx fx' : opt.facts.Facts} (round : HoistRound fi p q fx fx')
    {program : Program} {base : Nat} (code : ReferenceFunctionCode program round.source base) where
  before : SourcePoint round.source
  after : SourcePoint round.source
  writes : List Nat
  sourceReachable : Extracted.Reaches round.graph.succs before.row.val
  outside : bmem round.body before.row.val = false
  inside : bmem round.body after.row.val = true
  header : after.row.val = round.header.val
  entry : after.column = 0
  cfgEdge : code.cfg.edge (before.pc base) (after.pc base) writes
  transfer : SourceTransfer code.entry.params.val before after writes
  bypass : ∀ writer : SourcePoint round.source, bmem round.body writer.row.val = true →
    PathAvoids (CfgSuccessor code.cfg) (writer.pc base) base (before.pc base)

/-- A real source path into the loop reaches a first incoming edge and a
prefix that bypasses all in-loop definitions. -/
theorem HoistRound.first_entrance {fi : Usize} {p q : ssa.SsaProgram}
    {fx fx' : opt.facts.Facts} (round : HoistRound fi p q fx fx')
    {program : Program} {base : Nat} (code : ReferenceFunctionCode program round.source base)
    (fits : round.source.blocks.val.length < 2 ^ 32)
    (orderFits : round.graph.rpo.val.length < 2 ^ 32)
    (entryOutside : bmem round.body 0 = false)
    {finish : SourcePoint round.source} (walked : Relation.ReflTransGen (CfgSuccessor code.cfg) base
      (finish.pc base))
    (inside : bmem round.body finish.row.val = true) :
    Nonempty (FirstLoopEntrance round code) := by
  obtain ⟨atFinish, address, sourceWalk⟩ := ReferenceFunctionCode.lift_source_path code walked
  have exactSource : atFinish = finish := SourcePoint.pc_injective address
  subst atFinish
  suffices found : ∀ point, Relation.ReflTransGen (SourcePoint.movesTo code)
      (ReferenceFunctionCode.entryPoint code) point →
      Extracted.Reaches round.graph.succs point.row.val ∧
      ((bmem round.body point.row.val = false ∧
        ∀ writer : SourcePoint round.source, bmem round.body writer.row.val = true →
          PathAvoids (CfgSuccessor code.cfg) (writer.pc base) base (point.pc base)) ∨
        Nonempty (FirstLoopEntrance round code)) by
    rcases (found finish sourceWalk).2 with ⟨outside, _⟩ | entrance
    · rw [inside] at outside
      cases outside
    · exact entrance
  intro point path
  induction path with
  | refl =>
    have lookup := (ReferenceFunctionCode.entryPoint code).atRow
    have start : 0 < round.graph.succs.val.length := by
      rw [(Gvn.production_block_successors (Gvn.production_cfg_arrays round.built).1).1]
      exact (List.getElem?_eq_some_iff.mp lookup).1
    exact ⟨.entry start, .inl ⟨entryOutside, fun _ _ => .refl⟩⟩
  | @tail before after prefixPath step ih =>
    obtain ⟨writes, edge, transfer⟩ := step
    have reached : Extracted.Reaches round.graph.succs after.row.val := by
      rcases transfer.projects with same | sourceEdge
      · rw [same]
        exact ih.1
      · exact source_edge_reachable round.built fits before.atRow
          (List.getElem?_eq_some_iff.mp after.atRow).1 sourceEdge ih.1
    refine ⟨reached, ?_⟩
    rcases ih.2 with ⟨outside, avoids⟩ | alreadyEntered
    · cases now : bmem round.body after.row.val with
      | false =>
        refine .inl ⟨rfl, fun writer writerInside => (avoids writer writerInside).tail ⟨⟨writes, edge⟩, ?_⟩⟩
        intro equal
        have same := SourcePoint.pc_injective equal
        rw [same, writerInside] at now
        cases now
      | true =>
        obtain ⟨header, beginning⟩ :=
          SourceTransfer.first_inside round fits orderFits transfer ih.1 outside now
        exact .inr ⟨⟨before, after, writes, ih.1, outside, now, header, beginning,
          edge, transfer, avoids⟩⟩
    · exact .inr alreadyEntered

/-- The first visit to the loop is a header entry. The path up to that
visit has avoided every in-loop instruction's successful continuation. -/
theorem HoistRound.header_bypass {fi : Usize} {p q : ssa.SsaProgram}
    {fx fx' : opt.facts.Facts} (round : HoistRound fi p q fx fx')
    {program : Program} {base : Nat} (code : ReferenceFunctionCode program round.source base)
    (fits : round.source.blocks.val.length < 2 ^ 32)
    (orderFits : round.graph.rpo.val.length < 2 ^ 32)
    (entryOutside : bmem round.body 0 = false)
    {finish : SourcePoint round.source} (walked : Relation.ReflTransGen (CfgSuccessor code.cfg) base
      (finish.pc base))
    (inside : bmem round.body finish.row.val = true)
    {writer : SourcePoint round.source}
    (writerInside : bmem round.body writer.row.val = true)
    (writerAfter : 0 < writer.column) :
    PathAvoids (CfgSuccessor code.cfg) (writer.pc base) base
      (blockPc round.source base round.header.val) := by
  obtain ⟨first⟩ := round.first_entrance code fits orderFits entryOutside walked inside
  have atHeader : first.after.pc base = blockPc round.source base round.header.val := by
    simp only [SourcePoint.pc, first.header, first.entry, Nat.add_zero]
  refine atHeader ▸ (first.bypass writer writerInside).tail ⟨⟨first.writes, first.cfgEdge⟩, ?_⟩
  intro equal
  have same := SourcePoint.pc_injective equal
  exact Nat.ne_of_gt writerAfter (same ▸ first.entry)

end BeamcProofs.Opt.FullPassSound.Licm
