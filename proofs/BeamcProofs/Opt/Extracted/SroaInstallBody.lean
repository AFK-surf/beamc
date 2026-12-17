import BeamcProofs.Opt.Extracted.SroaInstallOutside
/-
  Inside the original, the target runs the worker.

  The worker sits after every function of the original's module, at the
  module's old end. Its rows hold the original's instructions and, but for
  converted returns, its terminators; lowered at its base they are the
  original's, with their exits moved along. Installing the wrapper moves the
  worker by the install layout. So at an offset of the original, the target
  block at the same offset of the installed worker is the original's block,
  moved twice: within the module to the worker, then by the layout
  (`AppliedOne.body_instr`, `AppliedOne.body_term`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc programLink layout_append)
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal

variable {p q : ssa.SsaProgram} {fi : Usize} {arity : U32} (out : AppliedOne p q fi arity)

/-- Moving an offset of the original to the same offset of the worker. -/
abbrev AppliedOne.toWorker (pc : Nat) : Nat := out.workerBase + (pc - out.base)

theorem AppliedOne.worker_placed :
    (out.worker, out.workerBase) ∈ moduleLayout out.appendedProgram out.module := by
  change (out.worker, out.workerBase) ∈ moduleLayout { p with functions := out.beforeCalls } out.module
  rw [layout_append out.appended]
  have workerModule : out.worker.mod_atom.val = out.module := by rw [out.workerHeader]
  simp [workerModule]

theorem AppliedOne.worker_member : out.worker ∈ out.appendedProgram.functions.val := by
  change out.worker ∈ out.beforeCalls.val
  rw [out.appended]
  simp

theorem AppliedOne.worker_module : out.worker.mod_atom.val = out.module := by rw [out.workerHeader]

theorem AppliedOne.worker_width : width out.worker = width out.original := by
  have same := out.worker_blockPc 0 0 out.worker.blocks.val.length
  simp only [Nat.sub_zero, Nat.zero_add] at same
  show blockPc out.worker 0 out.worker.blocks.val.length = blockPc out.original 0 out.original.blocks.val.length
  rw [same, out.workerLength]

/-- The worker's interval moves by a translation to the installed worker. -/
theorem AppliedOne.worker_layout {pc : Nat} (_inside : out.base ≤ pc) :
    out.layout out.module (out.toWorker pc) = out.workerTarget + (pc - out.base) := by
  have below := out.end_le_worker
  have moved : out.toWorker pc = out.workerBase + (pc - out.base) := rfl
  rw [out.layout_after (by omega), AppliedOne.workerTarget, out.layout_after below, moved]
  omega

section Code

variable {external : Exports} {source target : Program}
  (lowS : CoreToFullSsa.program (funIndex := none) out.appendedProgram external = some source)
  (lowT : CoreToFullSsa.program (funIndex := none) out.installedProgram (out.layout.exports external) = some target)
include lowS lowT

omit lowT in
/-- The worker's code in the source program. -/
theorem AppliedOne.worker_code : ∃ code : ReferenceFunctionCode source out.worker out.workerBase,
    code.resolve = (fun _ => none) ∧ code.link = programLink (funIndex := none) out.appendedProgram := by
  apply linked_reference_function_at lowS out.worker_member
  rw [out.worker_module]
  exact out.worker_placed

/-- The worker block at a source PC of the worker, moved to the target. -/
theorem AppliedOne.worker_target (consistent : CaptureConsistent p) {pc : Nat} {block : Block}
    (inside : out.base ≤ pc) (found : (source.blocks out.module)[out.toWorker pc]? = some block) :
    (target.blocks out.module)[out.workerTarget + (pc - out.base)]? =
      some (rewriteBlock (out.layout out.module) id block) := by
  have notOriginal : ¬ out.InOriginal ⟨out.module, out.toWorker pc⟩ := by
    rintro ⟨_, _, high⟩
    have := out.end_le_worker
    have moved : out.toWorker pc = out.workerBase + (pc - out.base) := rfl
    simp only at high
    omega
  rcases out.outside_block lowS lowT consistent notOriginal with ⟨none_, _⟩ | ⟨_, _, _, block', _, _, _, _, _, _, _,
      at_, _, moved⟩
  · rw [found] at none_
    cases none_
  · rw [found] at at_
    cases Option.some.inj at_
    rw [← out.worker_layout inside]
    exact moved

/-- **An instruction of the original runs in the installed worker**, its
failure exit moved to the worker and then by the layout. -/
theorem AppliedOne.body_instr (consistent : CaptureConsistent p) (code : ReferenceFunctionCode source out.original out.base)
    (link : code.link = programLink (funIndex := none) out.appendedProgram)
    {row col : Nat} {blk : ssa.SsaBlock} {ins : ssa.SsaInstr} {block : Block}
    (rowAt : out.original.blocks.val[row]? = some blk) (colAt : blk.instrs.val[col]? = some ins)
    (lowered : CoreToFullSsa.instr out.original out.base code.entry.params.val ins code.link = some block) :
    (target.blocks out.module)[out.workerTarget + (blockPc out.original out.base row + col - out.base)]? =
      some (rewriteBlock (out.layout out.module) id
        (rewriteInstructionExits (fun pc => pc) (fun pc => out.workerBase + (pc - out.base)) block)) := by
  obtain ⟨codeW, _, linkW⟩ := out.worker_code lowS
  obtain ⟨rowW, rowWAt, ret⟩ := out.returnRows row blk rowAt
  have instrs := ret.keeps_code.2.2
  have colWAt : rowW.instrs.val[col]? = some ins := by rw [instrs]; exact colAt
  obtain ⟨actualW, readW, loweredW⟩ := codeW.instruction_at rowWAt colWAt
  have entries : codeW.entry.params = code.entry.params := by
    obtain ⟨first, firstAt, params⟩ := out.worker_rows.entry code.entry code.entryRead
    rw [Option.some.inj (codeW.entryRead.symm.trans firstAt), params]
  rw [entries, linkW] at loweredW
  rw [link] at lowered
  have shifted := out.worker_instr out.base out.workerBase code.entry.params.val (programLink (funIndex := none) out.appendedProgram) ins
  rw [loweredW, lowered, Option.map_some] at shifted
  have position := out.worker_blockPc out.base out.workerBase row
  have low := blockPc_ge out.original out.base row
  rw [out.worker_module, position, Option.some.inj shifted] at readW
  have inside : out.base ≤ blockPc out.original out.base row + col := by omega
  have atWorker : out.toWorker (blockPc out.original out.base row + col) =
      out.workerBase + (blockPc out.original out.base row - out.base) + col := by
    simp only [AppliedOne.toWorker]
    omega
  rw [← atWorker] at readW
  exact out.worker_target lowS lowT consistent inside readW

/-- **A terminator of the original other than a converted return runs in the
installed worker**, its edges moved to the worker and then by the layout. -/
theorem AppliedOne.body_term (consistent : CaptureConsistent p) (code : ReferenceFunctionCode source out.original out.base)
    (link : code.link = programLink (funIndex := none) out.appendedProgram) (resolve : code.resolve = (fun _ => none))
    {row : Nat} {blk : ssa.SsaBlock} {term : Term}
    (rowAt : out.original.blocks.val[row]? = some blk) (retained : opt.sroa.return_value blk.term = ok (true, none))
    (lowered : CoreToFullSsa.term out.original out.base code.entry.params.val code.resolve blk.term code.link = some term) :
    (target.blocks out.module)[out.workerTarget + (blockPc out.original out.base row + blk.instrs.val.length - out.base)]? =
      some (rewriteBlock (out.layout out.module) id
        (rewriteBlock (fun pc => out.workerBase + (pc - out.base)) id (.control term))) := by
  obtain ⟨codeW, resolveW, linkW⟩ := out.worker_code lowS
  obtain ⟨rowW, rowWAt, ret⟩ := out.returnRows row blk rowAt
  have sameRow : rowW = blk := by
    cases ret with
    | retained => rfl
    | elements isReturn =>
      exfalso
      rw [isReturn] at retained
      simp only [opt.sroa.return_value] at retained
      split at retained
      · obtain ⟨_, _, same⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp retained
        simp at same
      · simp at retained
  subst sameRow
  obtain ⟨termW, readW, loweredW⟩ := codeW.terminator_at rowWAt
  have entries : codeW.entry.params = code.entry.params := by
    obtain ⟨first, firstAt, params⟩ := out.worker_rows.entry code.entry code.entryRead
    rw [Option.some.inj (codeW.entryRead.symm.trans firstAt), params]
  rw [entries, linkW, resolveW] at loweredW
  rw [link, resolve] at lowered
  have notTail : ∀ callee args, rowW.term ≠ .TailCallDirect callee args := by
    intro callee args same
    rw [same] at retained
    simp [opt.sroa.return_value] at retained
  have shifted := out.worker_term out.base out.workerBase code.entry.params.val (programLink (funIndex := none) out.appendedProgram)
    notTail
  rw [loweredW, lowered, Option.map_some, Option.map_some, Option.map_some] at shifted
  have position := out.worker_blockPc out.base out.workerBase row
  have low := blockPc_ge out.original out.base row
  rw [out.worker_module, position, Option.some.inj shifted] at readW
  have inside : out.base ≤ blockPc out.original out.base row + rowW.instrs.val.length := by omega
  have atWorker : out.toWorker (blockPc out.original out.base row + rowW.instrs.val.length) =
      out.workerBase + (blockPc out.original out.base row - out.base) + rowW.instrs.val.length := by
    simp only [AppliedOne.toWorker]
    omega
  rw [← atWorker] at readW
  exact out.worker_target lowS lowT consistent inside readW

end Code

end BeamcProofs.Opt.Extracted.Sroa
