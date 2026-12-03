import BeamcProofs.Opt.Extracted.SroaPhisCandidate
import BeamcProofs.Opt.Extracted.SroaPhisAllocation
import BeamcProofs.Opt.Extracted.SroaPhisEdges
import BeamcProofs.Opt.Extracted.SroaPhisReads
import BeamcProofs.Opt.Extracted.SroaPhisPredecessors

namespace BeamcProofs.Opt.Extracted.SroaPhis

open Aeneas Aeneas.Std Result BeamcCore.Opt

theorem Round.candidate {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts}
    (edit : Round fi p q facts next) :
    0 < edit.block.val ∧ ∃ edges, edit.allEdges.val[edit.block.val]? = some edges ∧
      ∃ candidate : Candidate edit.source edit.defs edges edit.block edit.position edit.arity,
        candidate.parameter = edit.tuple := by
  obtain ⟨positive, edges, read, ⟨candidate⟩⟩ := selects_candidate edit.select
  have blockEq := Option.some.inj (candidate.readBlock.symm.trans edit.atBlock)
  have same : candidate.parameter = edit.tuple := by
    have param := candidate.readParam
    rw [blockEq] at param
    exact Option.some.inj (param.symm.trans edit.atParameter)
  exact ⟨positive, edges, read, candidate, same⟩

theorem Round.new_parameters {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts}
    (edit : Round fi p q facts next) :
    edit.fresh.val.length = edit.arity.val ∧ edit.grown.blocks = edit.source.blocks ∧
      edit.grown.val_types.val = edit.source.val_types.val ++ List.replicate edit.arity.val .Term := by
  obtain ⟨width, grown, atGrown, unchanged, types⟩ := allocation edit.sourceAt edit.allocate
  have same := Option.some.inj (atGrown.symm.trans edit.grownAt)
  subst grown
  have empty : (alloc.vec.Vec.with_capacity ssa.ValId (UScalar.cast .Usize edit.arity)).val = [] := rfl
  have blocks := congrArg ssa.SsaFunction.blocks unchanged
  change edit.grown.blocks = edit.source.blocks at blocks
  exact ⟨by simpa only [empty, List.length_nil, Nat.zero_add] using width,
    blocks, types⟩

theorem Round.parameters_spliced {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts}
    (edit : Round fi p q facts next) :
    edit.parameters.val = spliceList edit.originalBlock.params.val edit.position.val edit.fresh.val := by
  obtain ⟨width, blocks, _⟩ := edit.new_parameters
  have len : edit.fresh.len = UScalar.cast .Usize edit.arity := by
    apply UScalar.eq_of_val_eq
    simpa only [alloc.vec.Vec.len_val, BeamcProofs.Ssa.cast_usize] using width
  have source := edit.atGrownBlock
  rw [blocks] at source
  have same := Option.some.inj (source.symm.trans edit.atBlock)
  have inside := (List.getElem?_eq_some_iff.mp edit.atParameter).1
  have checked := edit.capacityChecked
  rw [← len] at checked
  have spliced := splice_parameters checked (by simpa only [same] using inside) edit.replaceParameters
  simpa only [same] using spliced

theorem Round.edge_history {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts}
    (edit : Round fi p q facts next) :
    EdgeHistory edit.grownDefs.deref edit.predecessors edit.position
      { edit.grown with blocks := edit.grown.blocks.set edit.block { edit.grownBlock with params := edit.parameters } }
      edit.predecessors.val.length edit.edgesRewritten :=
  all_edge_edits edit.spliceEdges

theorem Round.same_predecessors {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts}
    (edit : Round fi p q facts next) :
    edit.allEdges.val[edit.block.val]? = some edit.predecessors := by
  let header := { edit.grownBlock with params := edit.parameters }
  let spliced := { edit.grown with blocks := edit.grown.blocks.set edit.block header }
  have termAt : (edit.grown.blocks.val.map ssa.SsaBlock.term)[edit.block.val]? = some edit.grownBlock.term := by
    simp only [List.getElem?_map, edit.atGrownBlock, Option.map_some]
  obtain ⟨within, termEq⟩ := List.getElem?_eq_some_iff.mp termAt
  have same : edit.source.blocks.val.map ssa.SsaBlock.term = spliced.blocks.val.map ssa.SsaBlock.term := by
    have blocks := edit.new_parameters.2.1
    change edit.source.blocks.val.map ssa.SsaBlock.term =
      (edit.grown.blocks.set edit.block { edit.grownBlock with params := edit.parameters }).val.map ssa.SsaBlock.term
    rw [← blocks, alloc.vec.Vec.set_val_eq, List.map_set]
    change _ = (edit.grown.blocks.val.map ssa.SsaBlock.term).set edit.block.val edit.grownBlock.term
    rw [← termEq, List.set_getElem_self within]
  exact edges_into ((in_edges_congr same).symm.trans edit.incoming) edit.selectPredecessors

/-- Every edge revisited by the splice loop was checked against an
actual incoming tuple in the original function. -/
theorem Round.checked_incoming {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts}
    (edit : Round fi p q facts next) {i : Nat} {edge : U32 × U32}
    (read : edit.predecessors.val[i]? = some edge) :
    ∃ width, UScalar.cast .U32 width = edit.arity ∧
      Nonempty (IncomingTuple edit.source edit.defs edit.position edge width) := by
  obtain ⟨_, predecessors, selected, candidate, _⟩ := edit.candidate
  have same := Option.some.inj (selected.symm.trans edit.same_predecessors)
  subst predecessors
  exact ⟨candidate.width, candidate.castWidth, candidate.arguments i edge read⟩

theorem Round.projection_history {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts}
    (edit : Round fi p q facts next) :
    ProjectionRows edit.tuple edit.fresh edit.edgesRewritten.blocks edit.identity
      edit.edgesRewritten.blocks.val.length edit.rows edit.substitutions :=
  projection_rows edit.dropReads

end BeamcProofs.Opt.Extracted.SroaPhis
