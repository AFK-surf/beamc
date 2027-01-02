import BeamcProofs.SsaSym.Pure

/-!
# Rule 8: the process-independent primitives outside `valueNumberable`

`makeTuple`, `boxI64`, `floatBox` and `floatUnbox` are not value-numbered (they allocate or are
float-only), but their reference semantics reads no runtime, module or process either. The rows
`ssa_sym` gives them in CUT-SWITCH rule 8 (`OP_MAKE_TUPLE`, `OP_BOX_I64`, `OP_FLOAT_BOX`,
`OP_FLOAT_UNBOX`) need the same row lemma as `execPrim_pure`; `execPrim_of_eval` is that lemma for
any evaluator that is process-independent.
-/

namespace BeamcProofs.SsaSym

open Spec FullMachine FullSsa

/-- Unfold a private definition of `Spec/FullPrim.lean` in the goal. -/
local elab "unfold_full_prim " helper:ident : tactic => do
  let declaration := Lean.mkPrivateNameCore `BeamcProofs.Spec.FullPrim
    (Lean.Name.append `BeamcProofs.Spec helper.getId.eraseMacroScopes)
  Lean.Elab.Tactic.unfoldTarget declaration

/-- `Prim.eval` on the four rule-8 primitives, without the process. -/
def extPureEval : Prim → List FullVal → PureOutcome
  | .makeTuple, args => .values [.tuple args]
  | .boxI64, [.i64 value] => .values [.int value.toInt]
  | .floatBox, [.f64 bits] => .values [.floatBits bits]
  | .floatUnbox, [.floatBits bits] => .values [.f64 bits]
  | .floatUnbox, [_] => .failed ⟨.error, .atom atomBadarith, .nil⟩
  | _, _ => .malformed

theorem eval_makeTuple (runtime : Runtime World) (caller : Nat) (process : Process World)
    (args : List FullVal) :
    Prim.eval runtime caller process .makeTuple args = (extPureEval .makeTuple args).at process := by
  simp only [Prim.eval]
  unfold_full_prim evalIndependent
  rfl

theorem eval_boxI64 (runtime : Runtime World) (caller : Nat) (process : Process World)
    (args : List FullVal) :
    Prim.eval runtime caller process .boxI64 args = (extPureEval .boxI64 args).at process := by
  simp only [Prim.eval]
  unfold_full_prim evalIndependent
  rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
  all_goals (try rfl)
  all_goals (cases a <;> rfl)

theorem eval_floatBox (runtime : Runtime World) (caller : Nat) (process : Process World)
    (args : List FullVal) :
    Prim.eval runtime caller process .floatBox args = (extPureEval .floatBox args).at process := by
  simp only [Prim.eval]
  unfold_full_prim evalIndependent
  rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
  all_goals (try rfl)
  all_goals (cases a <;> rfl)

theorem eval_floatUnbox (runtime : Runtime World) (caller : Nat) (process : Process World)
    (args : List FullVal) :
    Prim.eval runtime caller process .floatUnbox args = (extPureEval .floatUnbox args).at process := by
  simp only [Prim.eval]
  unfold_full_prim evalIndependent
  rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
  all_goals (try rfl)
  all_goals (cases a <;> rfl)

/-- `execPrim_pure` for any process-independent evaluator `R` of the row's primitive. -/
theorem execPrim_of_eval (runtime : Runtime World) (s : State World) (body : PrimBlock)
    (R : List FullVal → PureOutcome)
    (ev : ∀ args, body.op.eval runtime s.currentModule s.process args = (R args).at s.process)
    {dst : Nat} (single : body.replacements = [dst]) :
    execPrim runtime s body =
      match body.args.mapM (Operand.read s.frame.regs) with
      | none => .stuck
      | some args =>
        match R args with
        | .values [v] => .next [] (s.advance.withRegs (s.frame.regs.write dst v))
        | .values _ => .stuck
        | .failed exc =>
          match body.failBlock with
          | some target => jump runtime s target
          | none => s.raise exc
        | .malformed => .stuck := by
  unfold execPrim
  cases hargs : body.args.mapM (Operand.read s.frame.regs) with
  | none => rfl
  | some args =>
    simp only
    rw [ev args]
    cases hev : R args with
    | values vs =>
      simp only [PureOutcome.at]
      rcases vs with _ | ⟨v, _ | ⟨w, rest⟩⟩
      all_goals (simp [bindResults, single]; try rfl)
    | failed exc =>
      simp only [PureOutcome.at]
      cases body.failBlock <;> simp [TracedStep.prepend]
      · cases s.raise exc <;> rfl
      · rename_i target
        cases jump runtime s target <;> rfl
    | malformed => rfl

end BeamcProofs.SsaSym
