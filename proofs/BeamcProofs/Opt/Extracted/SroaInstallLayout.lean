import BeamcProofs.Opt.Extracted.SroaEditCode
import BeamcProofs.Opt.Extracted.SroaInstall
/-
  The program layout of installing a wrapper.

  Installing the wrapper replaces the original function, at its table index
  and linker base, by the wrapper with the same header
  (`AppliedOne.replacement`). The functions of the module placed after it
  move by the difference in size, everything else stays (`AppliedOne.layout`,
  a map on the PCs outside the original function). Every unchanged function,
  the appended worker included, is linked at its moved base like before
  (`AppliedOne.relocation`), and the closure and export tables move their
  entries by the same map.
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Specret (Values Blocks Functions Instructions)
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc programLink)

variable {p q : ssa.SsaProgram} {fi : Usize} {arity : U32}

theorem blockPc_ge (f : ssa.SsaFunction) (base row : Nat) : base ≤ blockPc f base row := by
  rw [RowCompaction.blockPc_rowOffset]
  exact Nat.le_add_right _ _

theorem blockPc_end_gt {f : ssa.SsaFunction} (base : Nat) (nonempty : f.blocks.val ≠ []) :
    base < blockPc f base f.blocks.val.length := by
  rw [RowCompaction.blockPc_rowOffset]
  obtain ⟨first, rest, split⟩ := List.exists_cons_of_ne_nil nonempty
  simp [RowCompaction.rowOffset, split]

theorem rowOffset_le (blocks : List ssa.SsaBlock) (row : Nat) :
    RowCompaction.rowOffset blocks row ≤ RowCompaction.rowOffset blocks blocks.length := by
  induction blocks generalizing row with
  | nil => simp [RowCompaction.rowOffset]
  | cons b rest ih =>
    cases row with
    | zero => simp [RowCompaction.rowOffset]
    | succ row =>
      have := ih row
      simp only [RowCompaction.rowOffset, List.take_succ_cons, List.map_cons, List.sum_cons, List.length_cons,
        List.take_length] at this ⊢
      omega

theorem blockPc_le_end (f : ssa.SsaFunction) (base row : Nat) :
    blockPc f base row ≤ blockPc f base f.blocks.val.length := by
  rw [RowCompaction.blockPc_rowOffset, RowCompaction.blockPc_rowOffset]
  exact Nat.add_le_add_left (rowOffset_le _ _) _

section Install

variable (out : AppliedOne p q fi arity)

/-- The program with the worker appended. -/
abbrev AppliedOne.appendedProgram : ssa.SsaProgram := { p with functions := out.beforeCalls }

/-- The program with the wrapper installed. -/
abbrev AppliedOne.installedProgram : ssa.SsaProgram := { p with functions := out.installed }

/-- Installing the wrapper replaces the original function. -/
def AppliedOne.replacement : FunctionReplacement out.appendedProgram out.installedProgram fi where
  original := out.original
  updated := out.wrapper
  sourceAt := out.original_at_appended
  output := by
    show { p with functions := out.installed } = { p with functions := out.beforeCalls.set fi out.wrapper }
    rw [out.installedShape]
  header := by
    obtain ⟨⟨modAtom, funAtom, conv, params, results⟩, ident⟩ := out.wrapper_header
    exact ⟨ident, modAtom, funAtom, conv, params, results⟩

/-- The original function's base in both linker layouts. -/
abbrev AppliedOne.base : Nat := out.replacement.referenceBase

/-- The end of the original function's code. -/
abbrev AppliedOne.originalEnd : Nat := blockPc out.original out.base out.original.blocks.val.length

/-- The end of the wrapper's code. -/
abbrev AppliedOne.wrapperEnd : Nat := blockPc out.wrapper out.base out.wrapper.blocks.val.length

/-- The PC layout of installing the wrapper: later code of the module moves
to follow the end of the wrapper. -/
def AppliedOne.layout : PcLayout := fun m pc =>
  if m = out.original.mod_atom.val ∧ out.originalEnd ≤ pc then out.wrapperEnd + (pc - out.originalEnd) else pc

theorem AppliedOne.original_nonempty : out.original.blocks.val ≠ [] := by
  obtain ⟨row, member, _⟩ := out.candidate.returns
  intro empty
  rw [empty] at member
  cases member

theorem AppliedOne.base_lt_end : out.base < out.originalEnd :=
  blockPc_end_gt out.base out.original_nonempty

theorem AppliedOne.layout_below (m : Nat) {pc : Nat} (below : pc < out.originalEnd) : out.layout m pc = pc := by
  unfold AppliedOne.layout
  exact ite_eq_right_iff.mpr (fun both => absurd both.2 (Nat.not_le_of_gt below))

theorem AppliedOne.layout_other {m : Nat} (other : m ≠ out.original.mod_atom.val) (pc : Nat) :
    out.layout m pc = pc := by
  unfold AppliedOne.layout
  exact ite_eq_right_iff.mpr (fun both => absurd both.1 other)

theorem AppliedOne.layout_after {pc : Nat} (later : out.originalEnd ≤ pc) :
    out.layout out.original.mod_atom.val pc = out.wrapperEnd + (pc - out.originalEnd) := by
  unfold AppliedOne.layout
  exact ite_eq_left_iff.mpr (fun fails => absurd ⟨rfl, later⟩ fails)

/-- **Every function's linker base moves by the layout.** -/
theorem AppliedOne.relocates : out.replacement.RelocatesEntries out.layout := by
  intro source target paired
  cases paired with
  | otherModule other => exact (out.layout_other other _).symm
  | @before f base prior =>
    have inside : base < out.originalEnd :=
      ((blockPc_ge f base f.blocks.val.length).trans prior).trans_lt out.base_lt_end
    exact (out.layout_below _ inside).symm
  | @after f base sameModule later =>
    simp only
    rw [sameModule]
    exact (out.layout_after later).symm
  | selected => exact (out.layout_below _ out.base_lt_end).symm

/-- Unchanged functions keep their code rows at their moved bases. -/
theorem AppliedOne.block_location {source target : ssa.SsaFunction × Nat}
    (paired : FunctionPlacement out.replacement source target) (other : source ≠ (out.original, out.base))
    (row : Nat) :
    blockPc target.1 target.2 row = out.layout source.1.mod_atom.val (blockPc source.1 source.2 row) := by
  cases paired with
  | otherModule other' => exact (out.layout_other other' _).symm
  | @before f base prior =>
    have inside : blockPc f base row < out.originalEnd :=
      ((blockPc_le_end f base row).trans prior).trans_lt out.base_lt_end
    exact (out.layout_below _ inside).symm
  | @after f base sameModule later =>
    simp only
    rw [sameModule]
    change out.originalEnd ≤ base at later
    have beyond : out.originalEnd ≤ blockPc f base row := later.trans (blockPc_ge f base row)
    change _ = out.layout out.original.mod_atom.val _
    rw [out.layout_after beyond]
    change blockPc f (out.wrapperEnd + (base - out.originalEnd)) row = out.wrapperEnd + (blockPc f base row - out.originalEnd)
    have moved := RowCompaction.blockPc_rowOffset f (out.wrapperEnd + (base - out.originalEnd)) row
    have stays := RowCompaction.blockPc_rowOffset f base row
    rw [moved, stays]
    omega
  | selected => exact absurd rfl other

/-- The closure table moves its entries by the layout. -/
theorem AppliedOne.linked_closures (consistent : CaptureConsistent p) :
    (programLink (funIndex := none) out.installedProgram).funs = out.layout.closures (programLink (funIndex := none) out.appendedProgram).funs := by
  apply reference_closures_of_preserved_counts out.layout
    (fun _ _ found => out.replacement.paired_functions found)
    (fun _ absent => out.replacement.no_function_lookup absent) (out.replacement.linked_entry out.relocates)
  intro index _ _ _ _
  have counts := out.installed_captures consistent index
  rw [out.installed_program] at counts
  exact counts

/-- **Every unchanged function is linked like before, at its moved base.** -/
theorem AppliedOne.relocation (consistent : CaptureConsistent p) {source target : ssa.SsaFunction × Nat}
    (paired : FunctionPlacement out.replacement source target) (other : source ≠ (out.original, out.base)) :
    ReferenceRelocation out.layout source.1 target.1 source.2 target.2
      (programLink (funIndex := none) out.appendedProgram) (programLink (funIndex := none) out.installedProgram) := by
  have same : target.1 = source.1 := by
    cases paired with
    | selected => exact absurd rfl other
    | otherModule => rfl
    | before => rfl
    | after => rfl
  refine ⟨by rw [same], by rw [same], fun _ => by rw [same], fun row _ => out.block_location paired other row,
    out.replacement.linked_callee out.relocates, out.replacement.linked_export_ids, ?_,
    out.replacement.linked_literals, by first | rfl | (exact moved.funIndex) | (exact relocation.funIndex)⟩
  rw [out.linked_closures consistent]
  exact out.layout.closure_signatures _

/-! ### The worker beside the original -/

theorem AppliedOne.worker_widths :
    out.worker.blocks.val.map (fun b => b.instrs.val.length + 1) =
      out.original.blocks.val.map (fun b => b.instrs.val.length + 1) := by
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_map]
  cases atWorker : out.worker.blocks.val[j]? with
  | none =>
    have outside := List.getElem?_eq_none_iff.mp atWorker
    rw [out.workerLength] at outside
    rw [List.getElem?_eq_none_iff.mpr outside]
  | some row =>
    obtain ⟨source, atSource, _, instrs, _⟩ := out.worker_rows.rows j row atWorker
    rw [atSource, Option.map_some, Option.map_some, instrs]

theorem AppliedOne.worker_blockPc (base relocated row : Nat) :
    blockPc out.worker relocated row = relocated + (blockPc out.original base row - base) := by
  rw [RowCompaction.blockPc_rowOffset, RowCompaction.blockPc_rowOffset]
  unfold RowCompaction.rowOffset
  rw [List.map_take, List.map_take, out.worker_widths]
  omega

theorem AppliedOne.worker_params (row : Nat) :
    (out.worker.blocks.val[row]?).map ssa.SsaBlock.params = (out.original.blocks.val[row]?).map ssa.SsaBlock.params := by
  cases atWorker : out.worker.blocks.val[row]? with
  | none =>
    have outside := List.getElem?_eq_none_iff.mp atWorker
    rw [out.workerLength] at outside
    rw [List.getElem?_eq_none_iff.mpr outside]
  | some edited =>
    obtain ⟨source, atSource, params, _, _⟩ := out.worker_rows.rows row edited atWorker
    rw [atSource, Option.map_some, Option.map_some, params]

/-- The worker reads the original's linker tables unchanged. -/
theorem AppliedOne.worker_link (link : CoreToFullSsa.Link) :
    ReferenceLinkRelocation (fun _ pc => pc) out.original out.worker link link := by
  refine ⟨by rw [out.workerHeader], fun id => ?_, rfl, rfl, rfl, rfl⟩
  cases link.callee id with
  | none => exact .absent
  | some callee => exact .present rfl rfl rfl rfl rfl rfl

/-- **A worker instruction is the original's, its failure exit moved with
the function.** -/
theorem AppliedOne.worker_instr (base relocated : Nat) (entry : List ssa.ValId) (link : CoreToFullSsa.Link)
    (instruction : ssa.SsaInstr) :
    CoreToFullSsa.instr out.worker relocated entry instruction link =
      (CoreToFullSsa.instr out.original base entry instruction link).map
        (rewriteInstructionExits (fun pc => pc) (fun pc => relocated + (pc - base))) := by
  have exits := referenceRelocatedContinuation (fun _ pc => relocated + (pc - base)) (base := base)
    (relocated := relocated) out.worker_params (fun row _ => out.worker_blockPc base relocated row)
    (BeamcProofs.Ssa.edgeOf instruction)
  have moved := (out.worker_link link).instructionWithExits (base := base) (relocated := relocated) entry
    instruction id (fun pc => relocated + (pc - base)) (fun _ _ => by rw [out.workerHeader])
    (by simpa only [Option.map_id, id_eq] using exits)
  rw [mapInstructionExits_self] at moved
  exact moved

/-- **A worker terminator other than a tail call is the original's, its
edges moved with the function.** -/
theorem AppliedOne.worker_term (base relocated : Nat) (entry : List ssa.ValId) (link : CoreToFullSsa.Link)
    {term : ssa.SsaTerm} (notTail : ∀ callee args, term ≠ .TailCallDirect callee args) :
    (CoreToFullSsa.term out.worker relocated entry (fun _ => none) term link).map Block.control =
      ((CoreToFullSsa.term out.original base entry (fun _ => none) term link).map Block.control).map
        (rewriteBlock (fun pc => relocated + (pc - base)) id) := by
  let shift : PcLayout := fun _ pc => relocated + (pc - base)
  let moved : CoreToFullSsa.Link := { link with callee := fun id => (link.callee id).map fun x => (x.1, relocated + (x.2 - base)) }
  have relink : ReferenceLinkRelocation shift out.original out.worker link moved := by
    refine ⟨by rw [out.workerHeader], fun id => ?_, rfl, rfl, rfl, by first | rfl | (exact moved.funIndex) | (exact relocation.funIndex)⟩
    show LinkedCallee shift (link.callee id) ((link.callee id).map fun x => (x.1, relocated + (x.2 - base)))
    cases link.callee id with
    | none => exact .absent
    | some callee => exact .present rfl rfl rfl rfl rfl rfl
  have relocated' := relink.terminator (base := base) (relocated := relocated) out.worker_params
    (fun row _ => out.worker_blockPc base relocated row) entry term
  have unlinked : CoreToFullSsa.term out.worker relocated entry (fun _ => none) term moved =
      CoreToFullSsa.term out.worker relocated entry (fun _ => none) term link := by
    cases term with
    | TailCallDirect callee args => exact absurd rfl (notTail callee args)
    | _ => rfl
  rw [← unlinked]
  exact relocated'

end Install

end BeamcProofs.Opt.Extracted.Sroa
