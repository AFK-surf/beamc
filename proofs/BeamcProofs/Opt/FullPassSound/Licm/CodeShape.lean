import BeamcProofs.Opt.FullPassSound.Gvn.ReferencePreemption
import BeamcProofs.Opt.FullPassSound.Gvn.CallAgreement

namespace BeamcProofs.Opt.FullPassSound.Licm

open Spec FullMachine FullSsa
open BeamcCore.Opt
open Extracted

private def DirectCode : Term → Prop
  | .callDirect .. | .callWorker .. | .callImport .. => True
  | _ => False

def InstructionCode : Block → Prop
  | .prim _ | .control (.checkReductions ..)
  | .control (.callDirect ..) | .control (.callWorker ..) | .control (.callImport ..)
  | .control (.callClosure ..) | .control (.callApply ..) => True
  | _ => False

def TerminatorCode : Term → Prop
  | .condBr .. | .ret .. | .retMany .. | .callDirect .. | .callWorker ..
  | .callImport .. | .callClosure .. | .callApply .. => True
  | _ => False

open Lean Elab Tactic in
local elab "simplifyBridge" helper:ident h:ident : tactic => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  let decl := mkIdent (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))
  evalTactic (← `(tactic| simp only [$decl:ident] at $h:ident))

local elab "referenceBridge%" helper:ident : term => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))

private abbrev directCallImpl := referenceBridge% directCall

private theorem bridge_bind_success (p : Option α) (next : α → Option β) (result : β) :
    (do let value ← p; next value : Option β) = some result ↔
      ∃ value, p = some value ∧ next value = some result := by
  cases p <;> simp

private theorem lowered_direct_shape {caller : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {id : ssa.FuncId} {args : List ssa.ValId}
    {mode : CallMode} {actual : Term}
    (lowered : directCallImpl caller entry link id args mode = some actual) :
    DirectCode actual := by
  change (referenceBridge% directCall) caller entry link id args mode = some actual at lowered
  simplifyBridge directCall lowered
  repeat' first
    | contradiction
    | rw [bridge_bind_success] at lowered
      obtain ⟨_, _, lowered⟩ := lowered
    | split at lowered
    | have equality := Option.some.inj lowered
      cases equality
      trivial

private theorem direct_is_instruction (t : Term) (shape : DirectCode t) :
    InstructionCode (.control t) := by cases t <;> first | exact shape | exact True.intro

private theorem direct_is_terminator (t : Term) (shape : DirectCode t) :
    TerminatorCode t := by cases t <;> first | exact shape | exact True.intro

theorem lowered_instruction_shape {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {source : ssa.SsaInstr} {actual : Block}
    (lowered : CoreToFullSsa.instr f base entry source link = some actual) :
    InstructionCode actual := by
  cases source
  case' CallDirect _ _ _ exit => cases exit
  case' CallBif _ _ _ _ exit => cases exit
  case' CallFun _ _ _ exit => cases exit
  case' CallApply _ _ _ _ exit => cases exit
  all_goals simp only [CoreToFullSsa.instr] at lowered
  all_goals
    repeat' first
      | contradiction
      | rw [bridge_bind_success] at lowered
        obtain ⟨_, _, lowered⟩ := lowered
      | rw [Option.map_eq_some_iff] at lowered
        obtain ⟨_, lowered, rfl⟩ := lowered
        first | exact direct_is_instruction _ (lowered_direct_shape lowered) | exact True.intro
      | simplifyBridge arith lowered
      | simplifyBridge divide lowered
      | split at lowered
      | have equal := Option.some.inj lowered
        cases equal
        exact True.intro

theorem lowered_terminator_shape {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {resolve : ssa.FuncId → Option Nat}
    {link : CoreToFullSsa.Link} {source : ssa.SsaTerm} {actual : Term}
    (lowered : CoreToFullSsa.term f base entry resolve source link = some actual) :
    TerminatorCode actual := by
  cases source
  all_goals simp only [CoreToFullSsa.term] at lowered
  all_goals
    repeat' first
      | contradiction
      | exact direct_is_terminator _ (lowered_direct_shape lowered)
      | rw [bridge_bind_success] at lowered
        obtain ⟨_, _, lowered⟩ := lowered
      | rw [Option.map_eq_some_iff] at lowered
        obtain ⟨_, _, rfl⟩ := lowered
        exact True.intro
      | split at lowered
      | have equal := Option.some.inj lowered
        cases equal
        exact True.intro

/-- The reference bridge can save a continuation for these source opcodes. -/
def SavingCallOpcode : ssa.SsaInstr → Prop
  | .CallDirect _ _ _ none | .CallBif _ _ _ _ none
  | .CallFun _ _ _ none | .CallApply _ _ _ _ none
  | .Prim _ (.Bif _ _ _) _ none => True
  | _ => False

theorem lowered_saving_call_opcode {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {source : ssa.SsaInstr}
    {actual : Term} {mode : CallMode}
    (lowered : CoreToFullSsa.instr f base entry source link = some (.control actual))
    (calls : Gvn.controlCallMode actual = some mode) :
    SavingCallOpcode source := by
  cases source
  case' CallDirect _ _ _ exit => cases exit
  case' CallBif _ _ _ _ exit => cases exit
  case' CallFun _ _ _ exit => cases exit
  case' CallApply _ _ _ _ exit => cases exit
  case' Prim _ op _ exit => cases op <;> cases exit
  case' RedsCheck cost =>
    have same := Option.some.inj lowered
    cases same
    cases calls
  all_goals try exact True.intro
  all_goals simp only [CoreToFullSsa.instr] at lowered
  case CmpEq | CmpLt =>
    split at lowered
    · rw [Option.map_eq_some_iff] at lowered
      obtain ⟨_, _, eq⟩ := lowered
      cases eq
    · cases lowered
  all_goals
    repeat' first
      | contradiction
      | rw [bridge_bind_success] at lowered
        obtain ⟨_, _, lowered⟩ := lowered
      | simplifyBridge arith lowered
      | simplifyBridge divide lowered
      | split at lowered
      | have equal := Option.some.inj lowered
        cases equal

end BeamcProofs.Opt.FullPassSound.Licm
