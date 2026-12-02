import BeamcProofs.Opt.FullPassSound.Dce.DefinitionSites
import BeamcProofs.Opt.FullPassSound.Dce.IncomingEdges
import BeamcProofs.Opt.FullPassSound.Gvn.VerifierGraph

namespace BeamcProofs.Opt.FullPassSound.Dce

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem)

open Extracted.InstDceLive
open Gvn (instructionCount)

theorem Selection.verified_definitions {source target : ssa.SsaFunction}
    (selection : Selection source target)
    (checked : ssa.verify.verify_code source = ok 0#u8)
    (fits : instructionCount source.blocks.val < 2 ^ 32) :
    ProductionDefinitions source selection.defs := by
  obtain ⟨graph, definitions, _, _, _, _, numbered, collected, _⟩ :=
    BeamcProofs.Ssa.verify_dom_checks source checked
  obtain ⟨distinct, bounded⟩ :=
    Gvn.collect_defs_layout (Gvn.verifier_definition_nodes_fit numbered fits) collected
  exact production_definitions distinct bounded selection.definitions

theorem verified_parameter_width {source : ssa.SsaFunction}
    (checked : ssa.verify.verify_code source = ok 0#u8)
    (fits : instructionCount source.blocks.val < 2 ^ 32)
    {block : ssa.SsaBlock} (member : block ∈ source.blocks.val) :
    block.params.val.length ≤ 2 ^ 32 := by
  obtain ⟨_, _, _, _, _, _, numbered, collected, _⟩ :=
    BeamcProofs.Ssa.verify_dom_checks source checked
  obtain ⟨distinct, _⟩ :=
    Gvn.collect_defs_layout (Gvn.verifier_definition_nodes_fit numbered fits) collected
  obtain ⟨before, after, layout⟩ := List.append_of_mem member
  have params : block.params.val.Nodup := by
    rw [layout, List.flatMap_append, List.flatMap_cons] at distinct
    have here := (List.nodup_append.mp (List.nodup_append.mp distinct).2.1).1
    exact (List.nodup_append.mp (show (Gvn.verifierBlockDefinitions block).Nodup from here)).1
  let toFin (value : ssa.ValId) : Fin (2 ^ 32) := ⟨value.val, value.bv.isLt⟩
  have injective : Function.Injective toFin := by
    intro a b equal
    apply UScalar.eq_of_val_eq
    exact congrArg Fin.val equal
  have distinctFin := params.map injective
  have cardinal := Finset.card_le_univ (s := (block.params.val.map toFin).toFinset)
  rw [List.toFinset_card_of_nodup distinctFin, List.length_map, Fintype.card_fin] at cardinal
  exact cardinal

theorem Selection.retained_reads_live {source target : ssa.SsaFunction}
    (selection : Selection source target) (locations : ProductionDefinitions source selection.defs)
    {row column : U32} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr} {input : Nat}
    (atBlock : source.blocks.val[row.val]? = some block)
    (atInstr : block.instrs.val[column.val]? = some instruction)
    (retained : selection.keep row.val column.val = true)
    (reads : InstructionUse instruction input) :
    bmem selection.live input = true :=
  kept_instruction_reads_live selection.exactLive atBlock atInstr
    (fun _ _ => locations.instr atBlock atInstr)
    ((selection.keep_at atBlock atInstr).mp retained) reads

theorem Selection.terminator_root_live {source target : ssa.SsaFunction}
    (selection : Selection source target) {block : ssa.SsaBlock} {input : Nat}
    (member : block ∈ source.blocks.val) (root : TerminatorRoot block.term input) :
    bmem selection.live input = true :=
  (selection.exactLive input).mpr (.seed (.inl ⟨block, member, .inr root⟩))

theorem Selection.abi_param_live {source target : ssa.SsaFunction}
    (selection : Selection source target) {value : ssa.ValId}
    (member : value ∈ selection.entry.params.val) :
    bmem selection.live value.val = true :=
  (selection.exactLive _).mpr (.seed (.inr ⟨value, member, rfl⟩))

private theorem reference_arm_args {term : ssa.SsaTerm} {arm : U32} {dest : ssa.BlockId}
    {args : alloc.vec.Vec ssa.ValId} (listed : (arm, dest, args) ∈ referenceArms term) :
    opt.ir.arm_args term arm = ok (some args) := by
  cases term <;> simp [referenceArms] at listed
  · obtain ⟨rfl, _, rfl⟩ := listed
    simp [opt.ir.arm_args]
  · have distinct : opt.ir.ARM_ELSE ≠ opt.ir.ARM_THEN := by simp [opt.ir.ARM_ELSE, opt.ir.ARM_THEN]
    rcases listed with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
    · simp [opt.ir.arm_args]
    · simp [opt.ir.arm_args, distinct]

private theorem edge_arg_at {f : ssa.SsaFunction} {block : ssa.SsaBlock} {pred arm index : U32}
    {dest : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId} {input : ssa.ValId}
    (atBlock : f.blocks.val[pred.val]? = some block)
    (listed : (arm, dest, args) ∈ referenceArms block.term)
    (atInput : args.val[index.val]? = some input) :
    opt.rewrite.edge_arg f pred arm (UScalar.cast .Usize index) = ok (some input) := by
  have atPred : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
        f.blocks (UScalar.cast .Usize pred) = ok block := by
    simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, atBlock]
  have atArg : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId)
        args (UScalar.cast .Usize index) = ok input := by
    simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, atInput]
  have bounded : UScalar.cast .Usize index < alloc.vec.Vec.len args := by
    simpa using (List.getElem?_eq_some_iff.mp atInput).1
  simp only [opt.rewrite.edge_arg, lift, bind_ok, atPred, reference_arm_args listed,
    ite_eq_left bounded, atArg]

/-- Every argument selected by a destination's live-parameter mask is marked
in the actual source worklist. The proof uses the same edge lookup as Rust. -/
theorem Selection.edge_input_live {source target : ssa.SsaFunction}
    (selection : Selection source target) (locations : ProductionDefinitions source selection.defs)
    (fit : source.blocks.val.length ≤ 2 ^ 32)
    (supported : ∀ block ∈ source.blocks.val, noSwitch block.term)
    {pred arm index : U32} {dest : ssa.BlockId} {block destination : ssa.SsaBlock}
    {args : alloc.vec.Vec ssa.ValId} {parameter input : ssa.ValId}
    (atBlock : source.blocks.val[pred.val]? = some block)
    (atDest : source.blocks.val[dest.val]? = some destination)
    (listed : (arm, dest, args) ∈ referenceArms block.term)
    (atParameter : destination.params.val[index.val]? = some parameter)
    (atInput : args.val[index.val]? = some input)
    (needed : bmem selection.live parameter.val = true) :
    bmem selection.live input.val = true := by
  obtain ⟨width, _, origins⟩ := production_incoming_edges fit supported selection.incoming
  have destInside := (List.getElem?_eq_some_iff.mp atDest).1
  have member := (origins dest.val (pred, arm)).mpr
    ⟨destInside, (List.getElem?_eq_some_iff.mp atBlock).1, block, dest, atBlock, rfl,
      (lists_reference_arm (supported block (List.mem_of_getElem? atBlock))).mpr ⟨args, listed⟩⟩
  have within : dest.val < selection.edges.val.length := width.symm ▸ destInside
  let incoming := selection.edges.val[dest.val]
  have rowAt : selection.edges.val[dest.val]? = some incoming :=
    List.getElem?_eq_getElem within
  exact live_parameter_input selection.exactLive (locations.param atDest atParameter) rowAt
    (by simpa only [incomingAt, rowAt, Option.map_some, Option.getD_some] using member)
    (edge_arg_at atBlock listed atInput) needed

end BeamcProofs.Opt.FullPassSound.Dce
