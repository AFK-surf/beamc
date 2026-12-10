import BeamcProofs.Opt.FullPassSound.Fold.PeepholeScopedWrite

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc slot slot_injective)

/-- A representative that occupies an original register is defined
before the aliased value in the source reference CFG. -/
def AliasDefinitionsDominate {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) (representative : ssa.ValId → ssa.ValId) : Prop :=
  ∀ {id : ssa.ValId} {definition representativeDefinition : Nat},
    id ≠ representative id →
    ReferenceWriteSite f base id definition →
    ReferenceWriteSite f base (representative id) representativeDefinition →
    DominatesFrom (CfgSuccessor code.cfg) base representativeDefinition definition

private theorem equal_dominating_writes {cfg : FunctionCfg} {first second : Nat}
    (path : Relation.ReflTransGen (CfgSuccessor cfg) cfg.entry second)
    (earlier : DominatesFrom (CfgSuccessor cfg) cfg.entry first second)
    (later : DominatesFrom (CfgSuccessor cfg) cfg.entry second first) : first = second := by
  by_contra different
  have pathToFirst := strict_dominator_prefix different path earlier
  rcases later with root | forces
  · rcases earlier with sameRoot | impossible
    · exact different (sameRoot.trans root.symm)
    · exact impossible (root.symm ▸ Relation.ReflTransGen.refl)
  · exact forces pathToFirst

private theorem cfg_path_of_avoidance {cfg : FunctionCfg} {excluded start finish : Nat}
    (avoidance : PathAvoids (CfgSuccessor cfg) excluded start finish) :
    Relation.ReflTransGen (CfgSuccessor cfg) start finish := by
  induction avoidance with
  | refl => exact .refl
  | tail _ edge ih => exact ih.tail edge.1

theorem reference_history_path {cfg : FunctionCfg} {runtime : Runtime World} {program : Program}
    {process : Process World} {args : List FullVal} {callers : List Continuation} {state : State World}
    (history : ReferenceRun cfg runtime program process args callers state) :
    Relation.ReflTransGen (CfgSuccessor cfg) cfg.entry state.frame.point.pc := by
  induction history with
  | entry => exact .refl
  | take _ _ edge ih => exact ih.tail ⟨_, edge⟩

theorem dominates_self {cfg : FunctionCfg} {pc : Nat} :
    DominatesFrom (CfgSuccessor cfg) cfg.entry pc pc := by
  by_cases root : pc = cfg.entry
  · exact .inl root
  · refine .inr fun path => ?_
    generalize finishAt : pc = finish at path ⊢
    cases path with
    | refl => exact root finishAt
    | tail _ step => exact step.2 rfl

/-- An original representative that dominates its aliased value's
write cannot be independently overwritten at a live successor. -/
theorem branch_alias_separated {program : Program} {f : ssa.SsaFunction} {base destination : Nat}
    (code : ReferenceFunctionCode program f base)
    {representativeId : ssa.ValId → ssa.ValId} {id : ssa.ValId}
    (verified : ssa.verify.verify_code f = .ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (path : Relation.ReflTransGen (CfgSuccessor code.cfg) base destination)
    (atDestination : ReferenceValueInScope code id destination)
    (overwritten : ReferenceWriteSite f base (representativeId id) destination)
    (dominates : ∀ writer, ReferenceWriteSite f base id writer →
      id ≠ representativeId id → ReferenceValueInScope code (representativeId id) writer) :
    ReferenceWriteSite f base id destination := by
  by_cases same : id = representativeId id
  · exact same.symm ▸ overwritten
  obtain ⟨writer, defined, available⟩ := atDestination
  have different : writer ≠ destination → False := by
    intro separate
    obtain ⟨previous, representative, earlier⟩ := dominates writer defined same
    have unique := verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits
    have atDestination := representative.unique unique overwritten
    subst previous
    have left := strict_dominator_prefix separate path available
    have writerPath := cfg_path_of_avoidance left
    exact separate (equal_dominating_writes writerPath earlier available).symm
  exact (Classical.byContradiction different : writer = destination) ▸ defined

/-- A reference write has the source definition recorded at the actual
successor. A side exit has no writes. -/
theorem reference_edge_write_site {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base)
    (before : Licm.SourcePoint f) {destination : Nat} {writes : List Nat} {id : ssa.ValId}
    (edge : code.cfg.edge (before.pc base) destination writes)
    (overwritten : slot code.entry.params.val id ∈ writes) : ReferenceWriteSite f base id destination := by
  obtain ⟨after, address, path⟩ := Licm.ReferenceFunctionCode.source_transfer code before edge
  rcases path with ⟨sameRow, nextColumn, instruction, found, written⟩ |
    ⟨_, empty, _, _, _, _⟩ | ⟨firstColumn, _, _, args⟩
  · rw [written] at overwritten
    obtain ⟨actual, defined, equal⟩ := List.mem_map.mp overwritten
    have site := ReferenceWriteSite.instruction (base := base) before.atRow found defined
    rw [slot_injective _ equal] at site
    rw [← address]
    simpa only [Licm.SourcePoint.pc, sameRow, nextColumn] using site
  · exact (List.not_mem_nil (empty ▸ overwritten)).elim
  · rw [args] at overwritten
    obtain ⟨actual, defined, equal⟩ := List.mem_map.mp overwritten
    have member : id ∈ after.block.params.val := slot_injective _ equal ▸ defined
    refine ⟨after.row.val, 0, after.block, after.block.params.val, after.atRow, rfl, member, ?_⟩
    rw [← address, Licm.SourcePoint.pc, firstColumn]

/-- A write can overwrite a representative only if it also rewrites the
alias's live source slot. An alias no longer in scope needs no agreement. -/
theorem reference_edge_separates_alias {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base)
    {representativeId : ssa.ValId → ssa.ValId} {id : ssa.ValId}
    (verified : ssa.verify.verify_code f = .ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32) (rowsFit : f.blocks.val.length < 2 ^ 32)
    (before : Licm.SourcePoint f) {destination : Nat} {writes : List Nat}
    (edge : code.cfg.edge (before.pc base) destination writes)
    (reach : Relation.ReflTransGen (CfgSuccessor code.cfg) base (before.pc base))
    (available : ReferenceValueInScope code id destination)
    (overwritten : slot code.entry.params.val (representativeId id) ∈ writes)
    (dominates : AliasDefinitionsDominate code representativeId) :
    slot code.entry.params.val id ∈ writes := by
  have representativeSite := reference_edge_write_site code before edge overwritten
  exact reference_edge_writes_definition code rowsFit before edge
    (branch_alias_separated code verified fits (reach.tail ⟨writes, edge⟩) available
      representativeSite (fun _ defined different => ⟨destination, representativeSite,
        dominates different defined representativeSite⟩))

end BeamcProofs.Opt.FullPassSound.Fold
