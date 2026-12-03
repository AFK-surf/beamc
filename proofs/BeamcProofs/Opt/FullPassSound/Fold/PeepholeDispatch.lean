import BeamcProofs.Opt.FullPassSound.Licm.CallPositions
import BeamcProofs.Opt.FullPassSound.Licm.CodeShape

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn

open Lean Elab Tactic in
local elab "unfold_core_bridge" helper:ident h:ident : tactic => do
  let mod := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  let decl := mkIdent (Lean.mkPrivateNameCore mod (mod.append helper.getId))
  evalTactic (← `(tactic| simp (config := {failIfUnchanged := true}) only [$decl:ident] at $h:ident))

private theorem option_success {α β : Type} {found : Option α} {cont : α → Option β} {result : β} :
    (found >>= cont) = some result ↔ ∃ a, found = some a ∧ cont a = some result := by
  cases found <;> simp

set_option maxHeartbeats 200000 in
theorem lowered_reduction_opcode {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {source : ssa.SsaInstr} {cost : Nat}
    (lowered : CoreToFullSsa.instr f base entry source link = some (.control (.checkReductions cost))) :
    ∃ words, source = .RedsCheck words := by
  cases source
  case' CallDirect _ _ _ exit => cases exit
  case' CallBif _ _ _ _ exit => cases exit
  case' CallFun _ _ _ exit => cases exit
  case' CallApply _ _ _ _ exit => cases exit
  case' Prim _ op _ exit => cases op <;> cases exit
  case RedsCheck => exact ⟨_, rfl⟩
  all_goals simp only [CoreToFullSsa.instr] at lowered
  all_goals
    iterate 28
      all_goals first
      | contradiction
      | (rw [option_success] at lowered
         obtain ⟨_, _, lowered⟩ := lowered)
      | (rw [Option.map_eq_some_iff] at lowered
         obtain ⟨_, lowered, equal⟩ := lowered
         cases equal)
      | unfold_core_bridge directCall lowered
      | unfold_core_bridge arith lowered
      | unfold_core_bridge divide lowered
      | split at lowered
      | cases Option.some.inj lowered

set_option maxHeartbeats 200000 in
theorem lowered_return_opcode {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {resolve : ssa.FuncId → Option Nat} {source : ssa.SsaTerm} {actual : Term}
    (lowered : CoreToFullSsa.term f base entry resolve source link = some actual)
    (returns : (∃ values, actual = .retMany values) ∨ ∃ value, actual = .ret value) :
    (∃ values, source = .Return values) ∨ source = .Unreachable := by
  rcases returns with ⟨values, rfl⟩ | ⟨value, rfl⟩
  all_goals cases source
  all_goals simp only [CoreToFullSsa.term] at lowered
  all_goals try first | exact .inl ⟨_, rfl⟩ | exact .inr rfl
  all_goals
    iterate 28
      all_goals first
      | contradiction
      | (rw [option_success] at lowered
         obtain ⟨_, _, lowered⟩ := lowered)
      | (rw [Option.map_eq_some_iff] at lowered
         obtain ⟨_, lowered, equal⟩ := lowered
         cases equal)
      | unfold_core_bridge directCall lowered
      | split at lowered
      | cases Option.some.inj lowered

theorem lowered_terminator_call_is_tail {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {resolve : ssa.FuncId → Option Nat} {source : ssa.SsaTerm}
    {actual : Term} {mode : CallMode}
    (lowered : CoreToFullSsa.term f base entry resolve source link = some actual)
    (calls : controlCallMode actual = some mode) : controlCallMode actual = some .tail := by
  cases mode with
  | tail => exact calls
  | keep dst => exact (Licm.lowered_terminator_no_call_return lowered calls (writes := [dst]) rfl).elim
  | keepMany dsts => exact (Licm.lowered_terminator_no_call_return lowered calls (writes := dsts) rfl).elim

end BeamcProofs.Opt.FullPassSound.Fold
