import BeamcProofs.SsaSym.Denote

/-!
# Group 2: pure primitives are independent of runtime, module and process

`eval_pure` shows that on the value-numberable primitives `Prim.eval` is `pureEval` with
the process threaded through unchanged and no event. `execPrim_pure` lifts it to the row.
-/

namespace BeamcProofs.SsaSym

open Spec FullMachine FullSsa

/-- Unfold a private definition of `Spec/FullPrim.lean` in the goal. -/
local elab "unfold_full_prim " helper:ident : tactic => do
  let declaration := Lean.mkPrivateNameCore `BeamcProofs.Spec.FullPrim
    (Lean.Name.append `BeamcProofs.Spec helper.getId.eraseMacroScopes)
  Lean.Elab.Tactic.unfoldTarget declaration

/-! One primitive at a time: unfold the reference evaluator, split the arguments only as
deep as its patterns look, and compare. -/

private theorem eval_pure_move (runtime : Runtime World) (caller : Nat)
    (process : Process World) (args : List FullVal) :
    Prim.eval runtime caller process .move args = (pureEval .move args).at process := by
  simp only [Prim.eval]
  unfold_full_prim evalIndependent
  (try unfold_full_prim arithmetic)
  (try unfold_full_prim divRem)
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  all_goals (try rfl)
  all_goals (cases a <;> (try rfl))
  all_goals (try (cases b <;> (try rfl)))
  all_goals
    first
    | rfl
    | (dsimp only [pureEval, pureArith, pureDivRem, PureOutcome.at, badarithExc]
       first
       | rfl
       | (split_ifs <;> rfl)
       | (split <;> rename_i heq <;> simp only [heq] <;> rfl))

private theorem arithOutcome_at (process : Process World) (o : Option FullVal) :
    arithOutcome process o = (pureArithOutcome o).at process := by
  match o with
  | none => rfl
  | some (.int r) =>
    simp only [arithOutcome, pureArithOutcome]
    cases intFits r <;> rfl
  | some (.floatBits _) => rfl
  | some v =>
    cases v
    all_goals first | rfl | (simp only [arithOutcome, pureArithOutcome]; split <;> rfl)

private theorem eval_pure_add (runtime : Runtime World) (caller : Nat)
    (process : Process World) (args : List FullVal) :
    Prim.eval runtime caller process .add args = (pureEval .add args).at process := by
  simp only [Prim.eval]
  unfold_full_prim evalIndependent
  unfold_full_prim arithmetic
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  all_goals (try rfl)
  dsimp only [pureEval, pureArith]
  exact arithOutcome_at _ _

private theorem eval_pure_sub (runtime : Runtime World) (caller : Nat)
    (process : Process World) (args : List FullVal) :
    Prim.eval runtime caller process .sub args = (pureEval .sub args).at process := by
  simp only [Prim.eval]
  unfold_full_prim evalIndependent
  unfold_full_prim arithmetic
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  all_goals (try rfl)
  dsimp only [pureEval, pureArith]
  exact arithOutcome_at _ _

private theorem eval_pure_mul (runtime : Runtime World) (caller : Nat)
    (process : Process World) (args : List FullVal) :
    Prim.eval runtime caller process .mul args = (pureEval .mul args).at process := by
  simp only [Prim.eval]
  unfold_full_prim evalIndependent
  unfold_full_prim arithmetic
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  all_goals (try rfl)
  dsimp only [pureEval, pureArith]
  exact arithOutcome_at _ _

private theorem eval_pure_fixnumChecked (op : I64Op) (runtime : Runtime World) (caller : Nat)
    (process : Process World) (args : List FullVal) :
    Prim.eval runtime caller process (.fixnumChecked op) args =
      (pureEval (.fixnumChecked op) args).at process := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · rfl
  · rfl
  · rw [Prim.eval_fixnumChecked]
    dsimp only [pureEval]
    cases fixnumArith op a b <;> rfl
  · rfl

set_option maxHeartbeats 1000000 in
private theorem eval_pure_intDiv (raw : Bool) (runtime : Runtime World) (caller : Nat)
    (process : Process World) (args : List FullVal) :
    Prim.eval runtime caller process (.intDiv raw) args = (pureEval (.intDiv raw) args).at process := by
  cases raw
  all_goals simp only [Prim.eval]
  all_goals unfold_full_prim evalIndependent
  all_goals (try unfold_full_prim arithmetic)
  all_goals (try unfold_full_prim divRem)
  all_goals rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  all_goals (try rfl)
  all_goals (cases a <;> (try rfl))
  all_goals (try (cases b <;> (try rfl)))
  all_goals
    first
    | rfl
    | (dsimp only [pureEval, pureArith, pureDivRem, PureOutcome.at, badarithExc]
       first
       | rfl
       | (split_ifs <;> rfl)
       | (split <;> rename_i heq <;> simp only [heq] <;> rfl))

set_option maxHeartbeats 1000000 in
private theorem eval_pure_intRem (raw : Bool) (runtime : Runtime World) (caller : Nat)
    (process : Process World) (args : List FullVal) :
    Prim.eval runtime caller process (.intRem raw) args = (pureEval (.intRem raw) args).at process := by
  cases raw
  all_goals simp only [Prim.eval]
  all_goals unfold_full_prim evalIndependent
  all_goals (try unfold_full_prim arithmetic)
  all_goals (try unfold_full_prim divRem)
  all_goals rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  all_goals (try rfl)
  all_goals (cases a <;> (try rfl))
  all_goals (try (cases b <;> (try rfl)))
  all_goals
    first
    | rfl
    | (dsimp only [pureEval, pureArith, pureDivRem, PureOutcome.at, badarithExc]
       first
       | rfl
       | (split_ifs <;> rfl)
       | (split <;> rename_i heq <;> simp only [heq] <;> rfl))

private theorem eval_pure_unboxI64 (runtime : Runtime World) (caller : Nat)
    (process : Process World) (args : List FullVal) :
    Prim.eval runtime caller process .unboxI64 args = (pureEval .unboxI64 args).at process := by
  simp only [Prim.eval]
  unfold_full_prim evalIndependent
  rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
  all_goals (try rfl)
  all_goals (cases a <;> (try rfl))
  all_goals
    rename_i value
    by_cases h : fixMin ≤ value ∧ value ≤ fixMax
    · have e : pureEval .unboxI64 [.int value] = .values [.i64 (Int64.ofInt value)] := by
        simp only [pureEval]
        rw [if_pos h]
      rw [e]
      exact if_pos h
    · have e : pureEval .unboxI64 [.int value] = .failed ⟨.error, .atom atomBadarg, .nil⟩ := by
        simp only [pureEval]
        rw [if_neg h]
      rw [e]
      exact if_neg h

private theorem eval_pure_checkedI64 (op : I64Op) (runtime : Runtime World) (caller : Nat)
    (process : Process World) (args : List FullVal) :
    Prim.eval runtime caller process (.checkedI64 op) args = (pureEval (.checkedI64 op) args).at process := by
  simp only [Prim.eval]
  unfold_full_prim evalIndependent
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  all_goals (try rfl)
  all_goals (try (cases a <;> (try rfl)))
  all_goals (try (cases b <;> (try rfl)))
  all_goals
    rename_i x y
    by_cases h : Int64.minValue.toInt ≤ op.eval x.toInt y.toInt ∧
        op.eval x.toInt y.toInt ≤ Int64.maxValue.toInt
    · have e : pureEval (.checkedI64 op) [.i64 x, .i64 y] =
          .values [.i64 (Int64.ofInt (op.eval x.toInt y.toInt))] := by
        simp only [pureEval]
        rw [if_pos h]
      rw [e]
      exact if_pos h
    · have e : pureEval (.checkedI64 op) [.i64 x, .i64 y] = .failed badarithExc := by
        simp only [pureEval]
        rw [if_neg h]
      rw [e]
      exact if_neg h

private theorem eval_pure_cmpI64Lt (runtime : Runtime World) (caller : Nat)
    (process : Process World) (args : List FullVal) :
    Prim.eval runtime caller process .cmpI64Lt args = (pureEval .cmpI64Lt args).at process := by
  simp only [Prim.eval]
  unfold_full_prim evalIndependent
  (try unfold_full_prim arithmetic)
  (try unfold_full_prim divRem)
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  all_goals (try rfl)
  all_goals (cases a <;> (try rfl))
  all_goals (try (cases b <;> (try rfl)))
  all_goals
    first
    | rfl
    | (dsimp only [pureEval, pureArith, pureDivRem, PureOutcome.at, badarithExc]
       first
       | rfl
       | (split_ifs <;> rfl)
       | (split <;> rename_i heq <;> simp only [heq] <;> rfl))

private theorem eval_pure_cmpI64Eq (runtime : Runtime World) (caller : Nat)
    (process : Process World) (args : List FullVal) :
    Prim.eval runtime caller process .cmpI64Eq args = (pureEval .cmpI64Eq args).at process := by
  simp only [Prim.eval]
  unfold_full_prim evalIndependent
  (try unfold_full_prim arithmetic)
  (try unfold_full_prim divRem)
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  all_goals (try rfl)
  all_goals (cases a <;> (try rfl))
  all_goals (try (cases b <;> (try rfl)))
  all_goals
    first
    | rfl
    | (dsimp only [pureEval, pureArith, pureDivRem, PureOutcome.at, badarithExc]
       first
       | rfl
       | (split_ifs <;> rfl)
       | (split <;> rename_i heq <;> simp only [heq] <;> rfl))

private theorem eval_pure_cmpI64LtTerm (runtime : Runtime World) (caller : Nat)
    (process : Process World) (args : List FullVal) :
    Prim.eval runtime caller process .cmpI64LtTerm args = (pureEval .cmpI64LtTerm args).at process := by
  simp only [Prim.eval]
  unfold_full_prim evalIndependent
  (try unfold_full_prim arithmetic)
  (try unfold_full_prim divRem)
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  all_goals (try rfl)
  all_goals (cases a <;> (try rfl))
  all_goals (try (cases b <;> (try rfl)))
  all_goals
    first
    | rfl
    | (dsimp only [pureEval, pureArith, pureDivRem, PureOutcome.at, badarithExc]
       first
       | rfl
       | (split_ifs <;> rfl)
       | (split <;> rename_i heq <;> simp only [heq] <;> rfl))

private theorem eval_pure_cmpI64EqTerm (runtime : Runtime World) (caller : Nat)
    (process : Process World) (args : List FullVal) :
    Prim.eval runtime caller process .cmpI64EqTerm args = (pureEval .cmpI64EqTerm args).at process := by
  simp only [Prim.eval]
  unfold_full_prim evalIndependent
  (try unfold_full_prim arithmetic)
  (try unfold_full_prim divRem)
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  all_goals (try rfl)
  all_goals (cases a <;> (try rfl))
  all_goals (try (cases b <;> (try rfl)))
  all_goals
    first
    | rfl
    | (dsimp only [pureEval, pureArith, pureDivRem, PureOutcome.at, badarithExc]
       first
       | rfl
       | (split_ifs <;> rfl)
       | (split <;> rename_i heq <;> simp only [heq] <;> rfl))

private theorem eval_pure_tupleGet (index : Nat) (runtime : Runtime World) (caller : Nat)
    (process : Process World) (args : List FullVal) :
    Prim.eval runtime caller process (.tupleGet index) args = (pureEval (.tupleGet index) args).at process := by
  simp only [Prim.eval]
  unfold_full_prim evalIndependent
  (try unfold_full_prim arithmetic)
  (try unfold_full_prim divRem)
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  all_goals (try rfl)
  all_goals (cases a <;> (try rfl))
  all_goals (try (cases b <;> (try rfl)))
  all_goals
    first
    | rfl
    | (dsimp only [pureEval, pureArith, pureDivRem, PureOutcome.at, badarithExc]
       first
       | rfl
       | (split_ifs <;> rfl)
       | (split <;> rename_i heq <;> simp only [heq] <;> rfl))

private theorem eval_pure_consHead (runtime : Runtime World) (caller : Nat)
    (process : Process World) (args : List FullVal) :
    Prim.eval runtime caller process .consHead args = (pureEval .consHead args).at process := by
  simp only [Prim.eval]
  unfold_full_prim evalIndependent
  (try unfold_full_prim arithmetic)
  (try unfold_full_prim divRem)
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  all_goals (try rfl)
  all_goals (cases a <;> (try rfl))
  all_goals (try (cases b <;> (try rfl)))
  all_goals
    first
    | rfl
    | (dsimp only [pureEval, pureArith, pureDivRem, PureOutcome.at, badarithExc]
       first
       | rfl
       | (split_ifs <;> rfl)
       | (split <;> rename_i heq <;> simp only [heq] <;> rfl))

private theorem eval_pure_consTail (runtime : Runtime World) (caller : Nat)
    (process : Process World) (args : List FullVal) :
    Prim.eval runtime caller process .consTail args = (pureEval .consTail args).at process := by
  simp only [Prim.eval]
  unfold_full_prim evalIndependent
  (try unfold_full_prim arithmetic)
  (try unfold_full_prim divRem)
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  all_goals (try rfl)
  all_goals (cases a <;> (try rfl))
  all_goals (try (cases b <;> (try rfl)))
  all_goals
    first
    | rfl
    | (dsimp only [pureEval, pureArith, pureDivRem, PureOutcome.at, badarithExc]
       first
       | rfl
       | (split_ifs <;> rfl)
       | (split <;> rename_i heq <;> simp only [heq] <;> rfl))

private theorem eval_pure_wrapI64 (op : I64Op) (runtime : Runtime World) (caller : Nat)
    (process : Process World) (args : List FullVal) :
    Prim.eval runtime caller process (.wrapI64 op) args = (pureEval (.wrapI64 op) args).at process := by
  simp only [Prim.eval]
  unfold_full_prim evalIndependent
  (try unfold_full_prim arithmetic)
  (try unfold_full_prim divRem)
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  all_goals (try rfl)
  all_goals (cases a <;> (try rfl))
  all_goals (try (cases b <;> (try rfl)))
  all_goals
    first
    | rfl
    | (dsimp only [pureEval, pureArith, pureDivRem, PureOutcome.at, badarithExc]
       first
       | rfl
       | (split_ifs <;> rfl)
       | (split <;> rename_i heq <;> simp only [heq] <;> rfl))

/-- The primitives `pureEval` interprets: the value-numberable ones and the representation
changes. -/
def pureOp (p : Prim) : Prop :=
  p.valueNumberable = true ∨ p = .boxI64 ∨ p = .floatBox ∨ p = .floatUnbox

/-- The representation changes are process-free too (`OP_BOX_I64` / `OP_FLOAT_*` nodes). -/
private theorem eval_pure_repr (op : Prim) (h : op = .boxI64 ∨ op = .floatBox ∨ op = .floatUnbox)
    (runtime : Runtime World) (caller : Nat) (process : Process World) (args : List FullVal) :
    op.eval runtime caller process args = (pureEval op args).at process := by
  rcases h with rfl | rfl | rfl
  all_goals simp only [Prim.eval]
  all_goals unfold_full_prim evalIndependent
  all_goals rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
  all_goals (try rfl)
  all_goals (cases a <;> rfl)

/-- A value-numberable primitive's outcome is a function of its arguments alone; it emits
no event and leaves the process unchanged. -/
theorem eval_pure (op : Prim) (pure : op.valueNumberable = true) (runtime : Runtime World)
    (caller : Nat) (process : Process World) (args : List FullVal) :
    op.eval runtime caller process args = (pureEval op args).at process := by
  cases op <;> simp only [Prim.valueNumberable, Bool.false_eq_true] at pure
  case move => exact eval_pure_move runtime caller process args
  case add => exact eval_pure_add runtime caller process args
  case sub => exact eval_pure_sub runtime caller process args
  case mul => exact eval_pure_mul runtime caller process args
  case intDiv => exact eval_pure_intDiv _ runtime caller process args
  case intRem => exact eval_pure_intRem _ runtime caller process args
  case unboxI64 => exact eval_pure_unboxI64 runtime caller process args
  case checkedI64 => exact eval_pure_checkedI64 _ runtime caller process args
  case wrapI64 => exact eval_pure_wrapI64 _ runtime caller process args
  case cmpI64Lt => exact eval_pure_cmpI64Lt runtime caller process args
  case cmpI64Eq => exact eval_pure_cmpI64Eq runtime caller process args
  case cmpI64LtTerm => exact eval_pure_cmpI64LtTerm runtime caller process args
  case cmpI64EqTerm => exact eval_pure_cmpI64EqTerm runtime caller process args
  case tupleGet => exact eval_pure_tupleGet _ runtime caller process args
  case consHead => exact eval_pure_consHead runtime caller process args
  case consTail => exact eval_pure_consTail runtime caller process args
  case fixnumChecked => exact eval_pure_fixnumChecked _ runtime caller process args

/-- `eval_pure` extended to `pureOp`. -/
theorem eval_pureOp (op : Prim) (pure : pureOp op) (runtime : Runtime World)
    (caller : Nat) (process : Process World) (args : List FullVal) :
    op.eval runtime caller process args = (pureEval op args).at process := by
  rcases pure with h | h
  · exact eval_pure op h runtime caller process args
  · exact eval_pure_repr op h runtime caller process args

/-- The row form of `eval_pure`. -/
theorem execPrim_pureOp (runtime : Runtime World) (s : State World) (body : PrimBlock)
    (pure : pureOp body.op) {dst : Nat} (single : body.replacements = [dst]) :
    execPrim runtime s body =
      match body.args.mapM (Operand.read s.frame.regs) with
      | none => .stuck
      | some args =>
        match pureEval body.op args with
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
    rw [eval_pureOp body.op pure runtime s.currentModule s.process args]
    cases hev : pureEval body.op args with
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

/-- Every `Op` code stands for a `pureEval` primitive. -/
theorem opRow_pure {o : Nat} {a : FullVal} {b : Option FullVal} {p : Prim}
    {args : List FullVal} (row : opRow o a b = some (p, args)) : pureOp p := by
  unfold opRow at row
  split at row <;> (try split_ifs at row) <;>
    first
    | (simp only [Option.some.injEq, Prod.mk.injEq] at row
       obtain ⟨rfl, rfl⟩ := row
       first | exact Or.inl rfl | simp [pureOp])
    | (simp at row)

/-- `execPrim_pureOp` on a value-numberable primitive. -/
theorem execPrim_pure (runtime : Runtime World) (s : State World) (body : PrimBlock)
    (pure : body.op.valueNumberable = true) {dst : Nat} (single : body.replacements = [dst]) :
    execPrim runtime s body =
      match body.args.mapM (Operand.read s.frame.regs) with
      | none => .stuck
      | some args =>
        match pureEval body.op args with
        | .values [v] => .next [] (s.advance.withRegs (s.frame.regs.write dst v))
        | .values _ => .stuck
        | .failed exc =>
          match body.failBlock with
          | some target => jump runtime s target
          | none => s.raise exc
        | .malformed => .stuck :=
  execPrim_pureOp runtime s body (Or.inl pure) single

end BeamcProofs.SsaSym
