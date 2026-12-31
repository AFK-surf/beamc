import BeamcProofs.Opt.FullPassSound.Fold.CheckedDirectTransition
import BeamcProofs.Opt.FullPassSound.Fold.ReferenceTransitions

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn

def NativeDirectTerm : Term → Prop
  | .callDirect .. | .callWorker .. => True
  | _ => False

def DirectInstruction (opcode : ssa.SsaInstr) : Prop :=
  ∃ destinations callee arguments failure, opcode = .CallDirect destinations callee arguments failure

/-- Control instructions in the reference bridge either check reductions or
save caller results. Returns and tail calls come from source terminators. -/
inductive InstructionControl : Term → Prop where
  | reductions (cost : Nat) : InstructionControl (.checkReductions cost)
  | saving {term : Term} {mode : CallMode} {destinations : List Nat} :
      controlCallMode term = some mode →
      callDestinations mode = some destinations →
      InstructionControl term

open Lean Elab Tactic in
local elab "unfold_instruction_bridge" helper:ident h:ident : tactic => do
  let mod := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  let decl := mkIdent (Lean.mkPrivateNameCore mod (mod.append helper.getId))
  evalTactic (← `(tactic| simp (config := {failIfUnchanged := true}) only [$decl:ident] at $h:ident))

private theorem option_success {α β : Type} {found : Option α} {continuation : α → Option β}
    {result : β} : (found >>= continuation) = some result ↔
      ∃ value, found = some value ∧ continuation value = some result := by
  cases found <;> simp

private theorem saving_one {term : Term} {dst : Nat}
    (mode : controlCallMode term = some (.keep dst)) : InstructionControl term :=
  .saving mode (destinations := [dst]) rfl

private theorem saving_import {m n dst : Nat} {args : List Operand} {opcode : ssa.SsaInstr} :
    InstructionControl (.callImport m n args (.keep dst)) ∧
      (NativeDirectTerm (.callImport m n args (.keep dst)) → DirectInstruction opcode) :=
  ⟨saving_one (dst := dst) rfl, False.elim⟩

private theorem saving_closure {callee : Operand} {dst : Nat} {args : List Operand} {opcode : ssa.SsaInstr} :
    InstructionControl (.callClosure callee args (.keep dst)) ∧
      (NativeDirectTerm (.callClosure callee args (.keep dst)) → DirectInstruction opcode) :=
  ⟨saving_one (dst := dst) rfl, False.elim⟩

private theorem saving_apply {module callee : Operand} {dst : Nat} {args : List Operand} {opcode : ssa.SsaInstr} :
    InstructionControl (.callApply module callee args (.keep dst)) ∧
      (NativeDirectTerm (.callApply module callee args (.keep dst)) → DirectInstruction opcode) :=
  ⟨saving_one (dst := dst) rfl, False.elim⟩

theorem instruction_control {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {opcode : ssa.SsaInstr} {term : Term}
    (lowered : CoreToFullSsa.instr f base entry opcode link = some (.control term)) :
    InstructionControl term ∧ (NativeDirectTerm term → DirectInstruction opcode) := by
  cases opcode
  case CallDirect destinations id args fail =>
    obtain ⟨_, _, _, _, code⟩ := checked_direct_instruction_code lowered
    exact ⟨.saving code.mode rfl, fun _ => ⟨destinations, id, args, fail, rfl⟩⟩
  case' CallBif _ _ _ _ exit => cases exit
  case' CallFun _ _ _ exit => cases exit
  case' CallApply _ _ _ _ exit => cases exit
  case' Prim _ op _ exit => cases op <;> cases exit
  all_goals simp only [CoreToFullSsa.instr] at lowered
  all_goals
    iterate 20
      all_goals first
      | contradiction
      | (rw [option_success] at lowered; obtain ⟨_, _, lowered⟩ := lowered)
      | (rw [Option.map_eq_some_iff] at lowered; obtain ⟨_, lowered, equal⟩ := lowered; cases equal)
      | unfold_instruction_bridge arith lowered
      | unfold_instruction_bridge divide lowered
      | split at lowered
      | cases Option.some.inj lowered
      | exact ⟨.reductions _, fun impossible => impossible.elim⟩
      | exact saving_import
      | exact saving_closure
      | exact saving_apply

theorem InstructionControl.not_return {term : Term} (control : InstructionControl term)
    (returns : (∃ operands, term = .retMany operands) ∨ (∃ operand, term = .ret operand)) : False := by
  rcases returns with ⟨_, rfl⟩ | ⟨_, rfl⟩
  all_goals cases control
  all_goals contradiction

theorem InstructionControl.saving_mode {term : Term} {mode : CallMode}
    (control : InstructionControl term) (atMode : controlCallMode term = some mode) :
    ∃ destinations, callDestinations mode = some destinations := by
  cases control with
  | reductions _ => cases atMode
  | saving called destinations =>
    cases Option.some.inj (called.symm.trans atMode)
    exact ⟨_, destinations⟩

/-- A lowered terminator with a call mode is a tail call. Its source
opcode determines whether the checker used a particular return row. -/
theorem terminator_call {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {source : ssa.SsaTerm} {actual : Term} {mode : CallMode}
    (lowered : CoreToFullSsa.term f base entry (fun _ => none) source link = some actual)
    (called : controlCallMode actual = some mode) :
    mode = .tail ∧
      ((∃ callee args, source = .TailCallDirect callee args) ∨ DynamicTailCall source) := by
  cases source
  case TailCallDirect id args =>
    obtain ⟨_, _, _, _, shape⟩ := checked_direct_tail_code lowered
    exact ⟨Option.some.inj (called.symm.trans shape.mode), .inl ⟨id, args, rfl⟩⟩
  case TailCallBif m n args =>
    cases Option.some.inj lowered
    exact ⟨Option.some.inj called.symm, .inr .builtin⟩
  case TailCallFun closure args =>
    cases Option.some.inj lowered
    exact ⟨Option.some.inj called.symm, .inr .closure⟩
  case TailCallApply m n args =>
    cases Option.some.inj lowered
    exact ⟨Option.some.inj called.symm, .inr .apply⟩
  all_goals
    simp only [CoreToFullSsa.term] at lowered
    repeat' first
      | contradiction
      | (rw [option_success] at lowered; obtain ⟨_, _, lowered⟩ := lowered)
      | cases Option.some.inj lowered

theorem DynamicTailCall.not_native_direct
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {resolve : ssa.FuncId → Option Nat}
    {source : ssa.SsaTerm} {actual : Term} (dynamic : DynamicTailCall source)
    (lowered : CoreToFullSsa.term f base entry resolve source link = some actual)
    (direct : NativeDirectTerm actual) : False := by
  cases dynamic <;> cases Option.some.inj lowered <;> exact direct

end BeamcProofs.Opt.FullPassSound.Fold
