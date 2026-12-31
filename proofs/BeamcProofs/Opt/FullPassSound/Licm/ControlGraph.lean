import BeamcProofs.Opt.FullPassSound.Licm.Predecessors
import BeamcProofs.Opt.FullPassSound.Licm.Preheader
import BeamcProofs.Opt.FullPassSound.Gvn.BlockSuccessors
import BeamcProofs.Opt.FullPassSound.Gvn.ReachIndex

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem contains_eq)
open BeamcProofs.Ssa (cast_usize termTargets)
open Gvn (blockSideExit)

def CoreEdge (block : ssa.SsaBlock) (target : U32) : Prop :=
  blockSideExit block target ∨ target ∈ termTargets block.term

private theorem block_count_value (f : ssa.SsaFunction) (fits : f.blocks.val.length < 2 ^ 32) :
    (UScalar.cast .U32 f.blocks.len).val = f.blocks.val.length := by
  rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, alloc.vec.Vec.len_val, Nat.mod_eq_of_lt fits]

/-- The normal and failure edges of an original code row are precisely the
predecessor relation tested by production LICM. -/
theorem cfg_edge_predecessor {f : ssa.SsaFunction} {graph : opt.cfg.Cfg}
    (built : opt.cfg.build f = ok graph) (fits : f.blocks.val.length < 2 ^ 32)
    {pred dest : U32} {block : ssa.SsaBlock} (source : f.blocks.val[pred.val]? = some block)
    (bounded : dest.val < f.blocks.val.length) :
    hasPredecessor graph dest.val pred ↔ CoreEdge block dest := by
  have succs := (Gvn.production_cfg_arrays built).1
  obtain ⟨length, recorded⟩ := Gvn.production_block_successors succs
  have inRange : pred.val < graph.succs.val.length := by
    rw [length]
    exact (List.getElem?_eq_some_iff.mp source).1
  let edges := graph.succs.val[pred.val]
  have actual : graph.succs.val[pred.val]? = some edges := List.getElem?_eq_getElem inRange
  obtain ⟨old, oldAt, exactEdges⟩ := recorded pred.val edges actual
  have oldIsSource : old = block := Option.some.inj (oldAt.symm.trans source)
  subst old
  have targetFit : dest < UScalar.cast .U32 f.blocks.len := by
    rw [UScalar.lt_equiv, block_count_value _ fits]
    exact bounded
  rw [production_predecessors built]
  constructor
  · rintro ⟨predIndex, below, id, found, lookup, t, inRow, n⟩
    have fromFits : predIndex.val < 2 ^ 32 := below.trans (length ▸ fits)
    have exactCast : (UScalar.cast .U32 predIndex).val = predIndex.val := by
      rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, Nat.mod_eq_of_lt fromFits]
    have fromValue : predIndex.val = pred.val := by
      simpa only [exactCast] using (congrArg UScalar.val id).symm
    rw [fromValue] at lookup
    have same : found = edges := Option.some.inj (lookup.symm.trans actual)
    subst found
    have same : t = dest := UScalar.eq_of_val_eq n
    subst t
    exact ((exactEdges dest).mp inRow).2
  · intro connected
    refine ⟨UScalar.cast .Usize pred, by simpa only [cast_usize] using inRange, ?_,
      edges, by simpa only [cast_usize] using actual, dest, (exactEdges dest).mpr ⟨targetFit, connected⟩, rfl⟩
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, cast_usize, UScalarTy.U32_numBits_eq]
    exact (Nat.mod_eq_of_lt (show pred.val < 2 ^ 32 from pred.bv.isLt)).symm

theorem source_edge_reachable {f : ssa.SsaFunction} {graph : opt.cfg.Cfg}
    (built : opt.cfg.build f = ok graph) (fits : f.blocks.val.length < 2 ^ 32)
    {pred dest : U32} {block : ssa.SsaBlock} (source : f.blocks.val[pred.val]? = some block)
    (bounded : dest.val < f.blocks.val.length) (connected : CoreEdge block dest)
    (reached : Extracted.Reaches graph.succs pred.val) :
    Extracted.Reaches graph.succs dest.val := by
  obtain ⟨length, known⟩ := Gvn.production_block_successors (Gvn.production_cfg_arrays built).1
  have inside : pred.val < graph.succs.val.length := by
    rw [length]
    exact (List.getElem?_eq_some_iff.mp source).1
  let edges := graph.succs.val[pred.val]
  have lookup : graph.succs.val[pred.val]? = some edges := List.getElem?_eq_getElem inside
  obtain ⟨old, oldAt, exactEdges⟩ := known pred.val edges lookup
  have same : old = block := Option.some.inj (oldAt.symm.trans source)
  subst old
  have targetFit : dest < UScalar.cast .U32 f.blocks.len := by
    rw [UScalar.lt_equiv, block_count_value _ fits]
    exact bounded
  exact .next lookup ((exactEdges dest).mpr ⟨targetFit, connected⟩) reached

/-- A dynamic source path in the original block graph is marked reachable
by the exact index used by the preheader scan. -/
theorem cfg_reachable_of_path {f : ssa.SsaFunction} {graph : opt.cfg.Cfg}
    (built : opt.cfg.build f = ok graph) (fits : graph.rpo.val.length < 2 ^ 32)
    {node : U32} (path : Extracted.Reaches graph.succs node.val) :
    cfgReachable graph node :=
  (Gvn.production_rpo_reachable built fits node).mpr <|
    Gvn.production_block_rpo_complete (Gvn.production_cfg_rpo built)
      (Gvn.production_cfg_arrays built).1 path

theorem HoistRound.crosses_header {fi : Usize} {p q : ssa.SsaProgram} {fx fx' : opt.facts.Facts}
    (round : HoistRound fi p q fx fx')
    (fits : round.source.blocks.val.length < 2 ^ 32)
    (orderFits : round.graph.rpo.val.length < 2 ^ 32)
    {pred dest : U32} {block : ssa.SsaBlock}
    (source : round.source.blocks.val[pred.val]? = some block)
    (bounded : dest.val < round.source.blocks.val.length) (connected : CoreEdge block dest)
    (path : Extracted.Reaches round.graph.succs pred.val)
    (outside : bmem round.body pred.val = false) (inside : bmem round.body dest.val = true) :
    dest.val = round.header.val := by
  exact round.closedBody.enter_only_at_header inside outside
    ((cfg_edge_predecessor round.built fits source bounded).mpr connected)
    (cfg_reachable_of_path round.built orderFits path)

theorem HoistRound.selected_incoming_edge {fi : Usize} {p q : ssa.SsaProgram} {fx fx' : opt.facts.Facts}
    (round : HoistRound fi p q fx fx')
    (fits : round.source.blocks.val.length < 2 ^ 32) (orderFits : round.graph.rpo.val.length < 2 ^ 32)
    {pred dest : U32} {block : ssa.SsaBlock} {outside : alloc.vec.Vec U32}
    (scanned : opt.licm.preheader_loop0 round.header round.body round.graph (alloc.vec.Vec.new _)
      0#usize = ok outside)
    (source : round.source.blocks.val[pred.val]? = some block)
    (bounded : dest.val < round.source.blocks.val.length)
    (connected : CoreEdge block dest)
    (path : Extracted.Reaches round.graph.succs pred.val)
    (header : dest.val = round.header.val) (exterior : bmem round.body pred.val = false) :
    pred ∈ outside.val := by
  apply (production_preheader_predecessors scanned pred).mpr
  have outsideLoop : opt.util.BitSet.contains round.body (UScalar.cast .Usize pred) = ok false := by
    rw [contains_eq, cast_usize, exterior]
  refine ⟨?_, outsideLoop, cfg_reachable_of_path round.built orderFits path⟩
  have incoming := (cfg_edge_predecessor round.built fits source bounded).mpr connected
  exact header ▸ incoming

end BeamcProofs.Opt.FullPassSound.Licm
