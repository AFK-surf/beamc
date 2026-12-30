import BeamcProofs.Opt.FullPassSound.Gvn.ReferenceLowering
import BeamcProofs.Opt.FullPassSound.Gvn.SoundScan
import BeamcProofs.Opt.FullPassSound.Licm.Retarget

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Extracted.CoreToFullSsa (Link instr)
open Gvn (ReferenceFunctionCode instructionCount referenceTypeReads verifierDestinations verifierBlockDefinitions)

local elab "coreHelper%" helper:ident : term => do
  let parent := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore parent (parent.append helper.getId))

private abbrev valueType := coreHelper% valueType
private abbrev isI64 := coreHelper% isI64
private abbrev divide := coreHelper% divide

private theorem i64_operand_bound {f : ssa.SsaFunction} {id : ssa.ValId} (raw : isI64 f id = true) :
    id.val < f.val_types.val.length := by
  change (match valueType f id with | some .I64 => true | _ => false) = true at raw
  cases ty : valueType f id with
  | none => simp [ty] at raw
  | some known =>
    exact (List.getElem?_eq_some_iff.mp ty).1

private theorem compare_bounds (f : ssa.SsaFunction) (lhs rhs : ssa.ValId) (test : Option Block)
    {actual : Block} (lowered : (if isI64 f lhs && isI64 f rhs then test else none) = some actual) :
    lhs.val < f.val_types.val.length ∧ rhs.val < f.val_types.val.length := by
  split at lowered
  · rename_i raw
    obtain ⟨l, r⟩ := Bool.and_eq_true_iff.mp raw
    exact ⟨i64_operand_bound l, i64_operand_bound r⟩
  · cases lowered

private theorem divide_operand_bounds {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    (remainder : Bool) (dst lhs rhs : ssa.ValId) (fail : ssa.BlockId) {block : Block}
    (lowered : divide f base entry remainder dst lhs rhs fail = some block) :
    lhs.val < f.val_types.val.length ∧ rhs.val < f.val_types.val.length := by
  change (do
    let raw ← match valueType f dst, valueType f lhs, valueType f rhs with
      | some .Term, some .Term, some .Term => some false
      | some .I64, some .I64, some .I64 => some true
      | _, _, _ => none
    let exit ← Gvn.referenceContinuation f base (some fail)
    some ((coreHelper% operation) entry (if remainder then .intRem raw else .intDiv raw)
      dst [Extracted.CoreToFullSsa.operand entry lhs, Extracted.CoreToFullSsa.operand entry rhs] exit)) =
      some block at lowered
  cases l : valueType f lhs with
  | none =>
    rw [l] at lowered
    generalize valueType f dst = destination at lowered
    generalize valueType f rhs = right at lowered
    cases destination with
    | none => cases lowered
    | some d => cases d <;> cases lowered
  | some left =>
    cases r : valueType f rhs with
    | none =>
      rw [l, r] at lowered
      generalize valueType f dst = destination at lowered
      cases destination with
      | none => cases lowered
      | some d => cases d <;> cases left <;> cases lowered
    | some right =>
      exact ⟨(List.getElem?_eq_some_iff.mp l).1, (List.getElem?_eq_some_iff.mp r).1⟩

/-- A reference instruction's consulted type IDs are in the original
table. LICM may append types while preserving these reads. -/
theorem reference_type_reads_fit {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {instruction : ssa.SsaInstr} {link : Link} {block : Block}
    (destinations : ∀ id ∈ verifierDestinations instruction, id.val < f.val_types.val.length)
    (translated : instr f base entry instruction link = some block) :
    ∀ id ∈ referenceTypeReads instruction, id.val < f.val_types.val.length := by
  intro id used
  cases instruction <;> simp only [referenceTypeReads, List.mem_nil_iff] at used
  case CmpEq dst lhs rhs =>
    have fits := compare_bounds f lhs rhs _ translated
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at used
    rcases used with rfl | rfl | rfl
    · exact destinations _ List.mem_cons_self
    · exact fits.1
    · exact fits.2
  case CmpLt dst lhs rhs =>
    have fits := compare_bounds f lhs rhs _ translated
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at used
    rcases used with rfl | rfl | rfl
    · exact destinations _ List.mem_cons_self
    · exact fits.1
    · exact fits.2
  case IntDiv dst lhs rhs fail =>
    have fits := divide_operand_bounds false dst lhs rhs fail translated
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at used
    rcases used with rfl | rfl | rfl
    · exact destinations _ List.mem_cons_self
    · exact fits.1
    · exact fits.2
  case IntRem dst lhs rhs fail =>
    have fits := divide_operand_bounds true dst lhs rhs fail translated
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at used
    rcases used with rfl | rfl | rfl
    · exact destinations _ List.mem_cons_self
    · exact fits.1
    · exact fits.2
  case Prim dsts op args fail =>
    split at used
    · exact destinations id (by simpa [verifierDestinations] using used)
    · exact absurd used List.not_mem_nil
  all_goals
    exact destinations id used

theorem verified_destination_bounds {f : ssa.SsaFunction}
    (checked : ssa.verify.verify_code f = ok 0#u8) (fit : instructionCount f.blocks.val < 2 ^ 32)
    {row : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    (atRow : row ∈ f.blocks.val) (atOpcode : instruction ∈ row.instrs.val) :
    ∀ id ∈ verifierDestinations instruction, id.val < f.val_types.val.length := by
  obtain ⟨_, _, _, _, _, _, numbered, collected, _⟩ := BeamcProofs.Ssa.verify_dom_checks f checked
  have bounded := (Gvn.collect_defs_layout (Gvn.verifier_definition_nodes_fit numbered fit) collected).2
  intro id written
  apply bounded
  exact List.mem_flatMap.mpr ⟨row, atRow, List.mem_append_right _
    (List.mem_flatMap.mpr ⟨instruction, atOpcode, written⟩)⟩

theorem reference_term_supported {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) : ∀ b ∈ f.blocks.val, ReferenceTerm b.term := by
  intro b inSource
  obtain ⟨i, found⟩ := List.getElem?_of_mem inSource
  obtain ⟨lowered, _, actual⟩ := code.terminator_at found
  cases original : b.term <;> try trivial
  rw [original] at actual
  cases actual

end BeamcProofs.Opt.FullPassSound.Licm
