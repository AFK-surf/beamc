import BeamcProofs.Opt.FullPassSound.Licm.Activation
import BeamcProofs.Opt.FullPassSound.Licm.ReferenceWalk
import BeamcProofs.Opt.FullPassSound.Gvn.CallAgreement

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Gvn
open Extracted.CoreToFullSsa (blockPc)

open Lean Elab Tactic in
local elab "unfoldDirectCall" h:ident : tactic => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  let decl := mkIdent (Lean.mkPrivateNameCore moduleName (moduleName.append `directCall))
  evalTactic (← `(tactic| simp only [$decl:ident] at $h:ident))

private theorem option_success {α β : Type} {found : Option α} {cont : α → Option β} {result : β}
    (executes : (found >>= cont) = some result) : ∃ a, found = some a ∧ cont a = some result := by
  cases found with
  | none => cases executes
  | some a => exact ⟨a, rfl, executes⟩

/-- The reference terminator bridge cannot make a saved continuation.
Every call that preserves the caller originated in an SSA instruction. -/
theorem lowered_terminator_no_call_return {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {resolve : ssa.FuncId → Option Nat} {link : Extracted.CoreToFullSsa.Link}
    {source : ssa.SsaTerm} {term : Term} {mode : CallMode} {writes : List Nat}
    (decoded : Extracted.CoreToFullSsa.term f base entry resolve source link = some term)
    (call : controlCallMode term = some mode) (saved : callDestinations mode = some writes) :
    False := by
  have impossible (ready : controlCallMode term = some .tail) : False := by
    have equal := Option.some.inj (ready.symm.trans call)
    subst mode
    cases saved
  cases source
  case Jump dest args =>
    simp only [Extracted.CoreToFullSsa.term] at decoded
    obtain ⟨_, _, finishes⟩ := option_success decoded
    cases Option.some.inj finishes
    cases call
  case Branch condition y ys n ns =>
    simp only [Extracted.CoreToFullSsa.term] at decoded
    obtain ⟨_, _, takes⟩ := option_success decoded
    obtain ⟨_, _, finishes⟩ := option_success takes
    cases Option.some.inj finishes
    cases call
  case TailCallDirect callee args =>
    simp only [Extracted.CoreToFullSsa.term] at decoded
    cases found : link.callee callee with
    | none =>
      rw [found] at decoded
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp decoded
      exact impossible rfl
    | some result =>
      rw [found] at decoded
      unfoldDirectCall decoded
      rw [found] at decoded
      obtain ⟨f, pc⟩ := result
      simp only [Bool.not_true, Bool.false_eq_true, ite_false] at decoded
      change (if f.param_types.val.length ≠ args.val.length then none else _) = some term at decoded
      split at decoded
      · cases decoded
      · split at decoded
        next _ =>
          split at decoded
          · cases Option.some.inj decoded
            exact impossible rfl
          · split at decoded
            · cases Option.some.inj decoded
              exact impossible rfl
            · cases decoded
        next _ =>
          split at decoded
          · cases decoded
          · obtain ⟨_, _, finishes⟩ := option_success decoded
            cases Option.some.inj finishes
            exact impossible rfl
  all_goals
    simp only [Extracted.CoreToFullSsa.term] at decoded
    cases decoded
  all_goals first | exact impossible rfl | cases call

theorem ReferenceInstructionAt.call_continuation_inside {program : Program} {f : ssa.SsaFunction} {base pc : Nat}
    {code : ReferenceFunctionCode program f base} {term : Term} {mode : CallMode} {writes : List Nat}
    (position : ReferenceInstructionAt code pc (.control term))
    (call : controlCallMode term = some mode) (saved : callDestinations mode = some writes) :
    code.cfg.contains (pc + 1) := by
  change base ≤ pc + 1 ∧ pc + 1 < base + code.compiled.size
  rw [← code.end_pc]
  cases position with
  | terminator row b t found pcAt decoded =>
    exact False.elim (lowered_terminator_no_call_return decoded call saved)
  | instruction row col b opcode actual atRow atCol pcAt lowered =>
    have before := (List.getElem?_eq_some_iff.mp atCol).1
    have limit := offset_in_rows atRow (col := col + 1) before
    change base ≤ pc + 1 ∧ pc + 1 < blockPc f base f.blocks.val.length
    rw [pcAt, RowCompaction.blockPc_rowOffset, RowCompaction.blockPc_rowOffset]
    omega

/-- The original and resumed control coordinates of a saving call lie in
the same SSA block. The CFG edge has precisely the call's result slots. -/
theorem ReferenceInstructionAt.saved_row {program : Program} {f : ssa.SsaFunction} {base pc : Nat}
    {code : ReferenceFunctionCode program f base} {term : Term} {mode : CallMode} {writes : List Nat}
    (position : ReferenceInstructionAt code pc (.control term))
    (call : controlCallMode term = some mode) (saved : callDestinations mode = some writes)
    (rowsFit : f.blocks.val.length < 2 ^ 32)
    (edge : code.cfg.edge pc (pc + 1) writes) :
    ∃ before after : SourcePoint f,
      before.pc base = pc ∧ after.pc base = pc + 1 ∧ after.row = before.row ∧
      SourceTransfer code.entry.params.val before after writes := by
  cases position with
  | terminator row b t found pcAt decoded =>
    exact False.elim (lowered_terminator_no_call_return decoded call saved)
  | instruction row col b opcode actual atRow atCol pcAt lowered =>
    have bound := (List.getElem?_eq_some_iff.mp atRow).1.trans rowsFit
    let rowIndex : U32 := UScalar.ofNatCore (row % 2 ^ UScalarTy.U32.numBits)
      (by exact Nat.mod_lt _ (by positivity))
    have exactRow : rowIndex.val = row := by
      simp only [rowIndex, UScalar.ofNatCore_val_eq, UScalarTy.U32_numBits_eq, Nat.mod_eq_of_lt bound]
    have inside := (List.getElem?_eq_some_iff.mp atCol).1
    let before : SourcePoint f := ⟨rowIndex, b, exactRow.symm ▸ atRow, col, inside.le⟩
    let following : SourcePoint f := { before with column := col + 1, inRow := inside }
    have thenPc : before.pc base = pc := by simp only [SourcePoint.pc, before, exactRow, pcAt]
    have nextPc : following.pc base = pc + 1 := by
      simp only [SourcePoint.pc, following, before, exactRow, pcAt, Nat.add_assoc]
    have nextEdge : code.cfg.edge (before.pc base) (pc + 1) writes := by rwa [thenPc]
    obtain ⟨after, address, transfer⟩ := ReferenceFunctionCode.source_transfer code before nextEdge
    have same := SourcePoint.pc_injective (address.trans nextPc.symm)
    subst after
    exact ⟨before, following, thenPc, nextPc, rfl, transfer⟩

end BeamcProofs.Opt.FullPassSound.Licm
