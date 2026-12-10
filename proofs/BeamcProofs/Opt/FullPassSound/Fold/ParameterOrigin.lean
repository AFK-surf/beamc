import BeamcProofs.Opt.FullPassSound.Fold.ReferenceFacts
import BeamcProofs.Opt.FullPassSound.Fold.RegisterHistory
import BeamcProofs.Opt.FullPassSound.Licm.ReferenceWalk

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (termTargets)
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc slot)
open Licm (SourcePoint)

variable {program : Program} {f : ssa.SsaFunction} {base : Nat}
  {code : ReferenceFunctionCode program f base} {runtime : Runtime World} {fi : Usize}
  {graph : opt.cfg.Cfg} {row : U32} {block : ssa.SsaBlock} {param : ssa.ValId}
  {before after : State World} {initial : Process World} {args : List FullVal} {callers : List Continuation}
  {writes : List Nat}

/-- A parameterized row is reached through a normal terminator edge.
Sequential continuations are after an instruction, and failure entries
carry no parameters. -/
private theorem parameter_predecessor
    (built : opt.cfg.build f = ok graph) (rowsFit : f.blocks.val.length < 2 ^ 32)
    (located : f.blocks.val[row.val]? = some block)
    (member : param ∈ block.params.val)
    (history : ReachableReferenceRun code.cfg runtime program initial args callers before)
    (cfgEdge : code.cfg.edge before.frame.point.pc after.frame.point.pc writes)
    (arrival : after.frame.point.pc = blockPc f base row.val) :
    ∃ fromPoint : SourcePoint f,
      Extracted.Reaches graph.succs fromPoint.row.val ∧
      before.frame.point.pc = blockPc f base fromPoint.row.val + fromPoint.block.instrs.val.length ∧
      row ∈ termTargets fromPoint.block.term ∧ writes = block.params.val.map (slot code.entry.params.val) := by
  obtain ⟨definitions, walk, _⟩ := history.run.functionRun.reaching
  obtain ⟨origin, sourcePC, reached⟩ := Licm.ReferenceFunctionCode.projects_walk code built rowsFit walk
  have fromEdge : code.cfg.edge (origin.pc base) after.frame.point.pc writes := sourcePC.symm ▸ cfgEdge
  obtain ⟨following, targetPC, takes⟩ := Licm.ReferenceFunctionCode.source_transfer code origin fromEdge
  let entry : SourcePoint f := ⟨row, block, located, 0, Nat.zero_le _⟩
  have same : following = entry := by
    apply SourcePoint.pc_injective (base := base)
    rw [targetPC, arrival]
    exact (Nat.add_zero _).symm
  rw [same] at takes
  rcases takes with ⟨_, column, _⟩ | ⟨_, _, _, _, _, empty⟩ | ⟨_, terminal, targets, written⟩
  · change 0 = origin.column + 1 at column
    omega
  · change block.params.val = [] at empty
    simp [empty] at member
  · exact ⟨origin, reached, by rw [← sourcePC, SourcePoint.pc, terminal], targets, written⟩

/-- Recover the real predecessor transition that wrote a non-entry block
parameter observed later in the activation. -/
theorem reference_parameter_origin {value : FullVal}
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (codeFit : instructionCount f.blocks.val < 2 ^ 32)
    (built : opt.cfg.build f = ok graph) (rowsFit : f.blocks.val.length < 2 ^ 32)
    (nonentry : row ≠ 0#u32)
    (located : f.blocks.val[row.val]? = some block)
    (member : param ∈ block.params.val)
    (realized : ReferenceSlotValues code runtime fi fi.val param.val value) :
    ∃ (before after : State World) (initial : Process World) (args : List FullVal)
      (callers : List Continuation) (origin : SourcePoint f),
      Extracted.Reaches graph.succs origin.row.val ∧
      ProgramReachable runtime program before ∧
      ReachableReferenceRun code.cfg runtime program initial args callers before ∧
      before.frame.point.pc = blockPc f base origin.row.val + origin.block.instrs.val.length ∧
      after.frame.point.pc = blockPc f base row.val ∧
      row ∈ termTargets origin.block.term ∧
      ReferenceTransfer runtime program before after (block.params.val.map (slot code.entry.params.val)) ∧
      after.frame.regs (slot code.entry.params.val param) = some value := by
  let originOf (v : FullVal) := ∃ (before after : State World) (initial : Process World) (args : List FullVal)
      (callers : List Continuation) (origin : SourcePoint f),
      Extracted.Reaches graph.succs origin.row.val ∧
      ProgramReachable runtime program before ∧
      ReachableReferenceRun code.cfg runtime program initial args callers before ∧
      before.frame.point.pc = blockPc f base origin.row.val + origin.block.instrs.val.length ∧
      after.frame.point.pc = blockPc f base row.val ∧
      row ∈ termTargets origin.block.term ∧
      ReferenceTransfer runtime program before after (block.params.val.map (slot code.entry.params.val)) ∧
      after.frame.regs (slot code.entry.params.val param) = some v
  obtain ⟨_, id, initial, args, callers, state, same, _, history, scope, read⟩ := realized
  cases UScalar.eq_of_val_eq same
  obtain ⟨writer, site, dominates⟩ := scope
  have paramSite : ReferenceWriteSite f base param (blockPc f base row.val) :=
    ⟨row.val, 0, block, block.params.val, located, rfl, member, (Nat.add_zero _).symm⟩
  have writerPc := site.unique (verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) codeFit) paramSite
  subst writer
  have notEntry : blockPc f base row.val ≠ code.cfg.entry := by
    intro equal
    have entryRow : f.blocks.val[0]? = some code.entry := by
      simpa only [List.head?_eq_getElem?] using code.entryRead
    let first : SourcePoint f := ⟨0#u32, code.entry, entryRow, 0, Nat.zero_le _⟩
    let current : SourcePoint f := ⟨row, block, located, 0, Nat.zero_le _⟩
    have pc : current.pc base = first.pc base := by
      change blockPc f base row.val + 0 = base
      exact (Nat.add_zero _).trans equal
    exact nonentry (congrArg SourcePoint.row (SourcePoint.pc_injective pc))
  have commits {before after : State World} {writes : List Nat}
      (earlier : ReachableReferenceRun code.cfg runtime program initial args callers before)
      (_ : ReferenceTransfer runtime program before after writes)
      (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc writes)
      (arrival : after.frame.point.pc = blockPc f base row.val) :
      slot code.entry.params.val param ∈ writes := by
    obtain ⟨_, _, _, _, destinations⟩ :=
      parameter_predecessor built rowsFit located member earlier edge arrival
    rw [destinations]
    exact List.mem_map_of_mem member
  have checks {before after : State World} {writes : List Nat}
      (earlier : ReachableReferenceRun code.cfg runtime program initial args callers before)
      (reachable : ProgramReachable runtime program before)
      (transfer : ReferenceTransfer runtime program before after writes)
      (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc writes)
      (written : slot code.entry.params.val param ∈ writes) (result : FullVal)
      (stored : after.frame.regs (slot code.entry.params.val param) = some result) :
      originOf result := by
    have arrival := code.write_only_at (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) codeFit paramSite
      (earlier.run.functionRun.inFunction code.closed) edge written
    obtain ⟨sourcePoint, reached, pc, targets, rfl⟩ :=
      parameter_predecessor built rowsFit located member earlier edge arrival
    exact ⟨before, after, initial, args, callers, sourcePoint, reached, reachable, earlier,
      pc, arrival, targets, transfer, stored⟩
  obtain ⟨result, stored, origin⟩ := reference_dominating_read (valid := originOf) history dominates
    (fun h => False.elim (notEntry h)) commits checks
  exact Option.some.inj (stored.symm.trans read) ▸ origin

end BeamcProofs.Opt.FullPassSound.Fold
